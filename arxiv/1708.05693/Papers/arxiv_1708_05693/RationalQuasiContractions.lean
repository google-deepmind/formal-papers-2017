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

import PaperLib.Topology.FixedPoint.ComparisonFunction

/-!
# Rational-Type Quasi-Contractions and Theorem 4.1 (`arXiv:1708.05693v1`)

Section 4 of D. K. Patel, P. R. Patle, L. Budhia, and D. Gopal, *Coincidence point results involving
a generalized class of simulation functions* (`arXiv:1708.05693v1`, `main.tex`), covering:

- `orbitDiam`: finite Picard–Jungck orbit diameter $\delta[\mathcal{O}(y_k; n)]$,
- `existsUnique_isPointOfCoincidence_of_quasiRat_le`: sharp rational quasi-contraction theorem
  guarded by $gx \neq gy$ without requiring auxiliary $C$-class upper bounds or sequential
  $\limsup$ assumption `(iii)`,
- `existsUnique_isPointOfCoincidence_of_quasiRat_cClass` and
  `existsUnique_isPointOfCoincidence_of_quasiRat_modCG`: repaired formulations of Theorem 4.1
  adding the missing guard $gx \neq gy$,
- `not_unrestricted_rationalQuasi_at_coincidence` and
  `not_exists_coincidence_of_unrestricted_rationalQuasi`: formal proofs that literal unguarded
  Theorem 4.1 (Eq. `(4.1)` for all $x, y \in X$) fails at every coincidence point and is therefore
  vacuous on every nonempty metric space.

## Main declarations

- `orbitDiam`: finite orbit diameter $\delta[\mathcal{O}(y_k; n)]$.
- `existsUnique_isPointOfCoincidence_of_quasiRat_le`: sharp rational quasi-contraction coincidence
  point theorem with guard $gx \neq gy$.
- `existsUnique_isPointOfCoincidence_of_quasiRat_cClass`: repaired Theorem 4.1 in $C_G$-threshold
  form (`0 ≤ cG` and `(4.1)` for $gx \neq gy$).
- `existsUnique_isPointOfCoincidence_of_quasiRat_modCG`: repaired Theorem 4.1 using modified
  property $C_G^m$ (`HasModCGProperty`) and assumption `(iii)` with guard $gx \neq gy$.
- `not_unrestricted_rationalQuasi_at_coincidence`,
  `not_exists_coincidence_of_unrestricted_rationalQuasi`: disproofs of the unguarded literal
  condition `(4.1)`.

## Source correspondence

- Section 4 orbit diameter (`main.tex`, lines 411–412): `orbitDiam`
- Theorem 4.1 (`main.tex`, lines 427–533, repaired with $gx \neq gy$):
  `existsUnique_isPointOfCoincidence_of_quasiRat_le`,
  `existsUnique_isPointOfCoincidence_of_quasiRat_cClass`,
  `existsUnique_isPointOfCoincidence_of_quasiRat_modCG`
- Statement discrepancy disproofs (`main.tex`, lines 429–431):
  `not_unrestricted_rationalQuasi_at_coincidence`,
  `not_exists_coincidence_of_unrestricted_rationalQuasi`

## Formalization notes

Theorem 4.1 (line 430 of `main.tex`) omits the guard $gx \neq gy$ (or $m(x, y) > 0$) in `(4.1)`.
Taking $x = y = v$ at any coincidence point $v$ yields $m(v, v) = d(fv, fv) = 0$ and
$0 \le C_G \le 0 < G(0, 0) \le 0$, making the literal unguarded statement vacuous on every nonempty
metric space; see `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1708_05693

section OrbitDiameter

/-- Diameter $\delta[\mathcal{O}(y_k; n)]$ of the finite orbit segment $\{y_k, \dots, y_{k+n}\}$.
-/
noncomputable def orbitDiam {X : Type*} [PseudoMetricSpace X] (y : ℕ → X) (k n : ℕ) : ℝ :=
  (Finset.Icc k (k + n) ×ˢ Finset.Icc k (k + n)).sup'
    (Finset.Nonempty.product (Finset.nonempty_Icc.mpr (Nat.le_add_right k n))
      (Finset.nonempty_Icc.mpr (Nat.le_add_right k n)))
    fun p ↦ dist (y p.1) (y p.2)

/-- Explicit unfolding identity for `orbitDiam`. -/
lemma orbitDiam_def {X : Type*} [PseudoMetricSpace X] (y : ℕ → X) (k n : ℕ) :
    orbitDiam y k n =
      (Finset.Icc k (k + n) ×ˢ Finset.Icc k (k + n)).sup'
        (Finset.Nonempty.product (Finset.nonempty_Icc.mpr (Nat.le_add_right k n))
          (Finset.nonempty_Icc.mpr (Nat.le_add_right k n)))
        fun p ↦ dist (y p.1) (y p.2) :=
  rfl

/-- Nonnegativity of `orbitDiam y k n`. -/
lemma orbitDiam_nonneg {X : Type*} [PseudoMetricSpace X] (y : ℕ → X) (k n : ℕ) :
    0 ≤ orbitDiam y k n := by
  have hk : (k, k) ∈ Finset.Icc k (k + n) ×ˢ Finset.Icc k (k + n) :=
    Finset.mem_product.mpr ⟨Finset.left_mem_Icc.mpr (Nat.le_add_right k n),
      Finset.left_mem_Icc.mpr (Nat.le_add_right k n)⟩
  calc
    (0 : ℝ) = dist (y k) (y k) := (dist_self _).symm
    _ ≤ orbitDiam y k n := by
      rw [orbitDiam_def]
      exact Finset.le_sup' (fun p : ℕ × ℕ ↦ dist (y p.1) (y p.2)) hk

/-- Every pairwise distance inside $\{y_k, \dots, y_{k+n}\}$ is bounded by `orbitDiam y k n`. -/
lemma dist_le_orbitDiam {X : Type*} [PseudoMetricSpace X] (y : ℕ → X) {k n i j : ℕ}
    (hi₁ : k ≤ i) (hi₂ : i ≤ k + n) (hj₁ : k ≤ j) (hj₂ : j ≤ k + n) :
    dist (y i) (y j) ≤ orbitDiam y k n := by
  rw [orbitDiam_def]
  have hij : (i, j) ∈ Finset.Icc k (k + n) ×ˢ Finset.Icc k (k + n) :=
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hi₁, hi₂⟩, Finset.mem_Icc.mpr ⟨hj₁, hj₂⟩⟩
  exact Finset.le_sup' (fun p : ℕ × ℕ ↦ dist (y p.1) (y p.2)) hij

/-- Upper-bound characterization for `orbitDiam y k n`. -/
lemma orbitDiam_le_iff {X : Type*} [PseudoMetricSpace X] {y : ℕ → X} {k n : ℕ} {r : ℝ} :
    orbitDiam y k n ≤ r ↔
      ∀ i j : ℕ, k ≤ i → i ≤ k + n → k ≤ j → j ≤ k + n → dist (y i) (y j) ≤ r := by
  constructor
  · intro h i j hi₁ hi₂ hj₁ hj₂
    exact le_trans (dist_le_orbitDiam y hi₁ hi₂ hj₁ hj₂) h
  · intro h
    rw [orbitDiam_def]
    refine Finset.sup'_le _ _ fun p hp ↦ ?_
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_Icc.mp hp1 with ⟨hi₁, hi₂⟩
    rcases Finset.mem_Icc.mp hp2 with ⟨hj₁, hj₂⟩
    exact h p.1 p.2 hi₁ hi₂ hj₁ hj₂

end OrbitDiameter

section RationalQuasiHelpers

open Filter
open scoped Topology

private lemma ratComparison_le_one {t : ℝ} (ht : 0 ≤ t) : ratComparison t ≤ 1 := by
  rw [ratComparison_apply]
  exact (div_le_one (by linarith)).mpr (by linarith)

private lemma ratComparison_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ratComparison t :=
  isComparisonFunction_ratComparison.mapsTo ht

private lemma picard_step_quasiM_le_orbitDiam {X : Type*} [PseudoMetricSpace X]
    {f g : X → X} {x y : ℕ → X} (hstep : ∀ n, f (x n) = g (x (n + 1)))
    (hy : ∀ n, y n = f (x n)) {k n i j : ℕ} (hi₁ : k + 1 ≤ i) (hi₂ : i ≤ k + 1 + n)
    (hj₁ : k + 1 ≤ j) (hj₂ : j ≤ k + 1 + n) :
    quasiM f g (x i) (x j) ≤ orbitDiam y k (n + 1) := by
  rcases i with _ | i'
  · omega
  rcases j with _ | j'
  · omega
  have hik : k ≤ i' := by omega
  have hib : i' ≤ k + (n + 1) := by omega
  have hi1b : i' + 1 ≤ k + (n + 1) := by omega
  have hjk : k ≤ j' := by omega
  have hjb : j' ≤ k + (n + 1) := by omega
  have hj1b : j' + 1 ≤ k + (n + 1) := by omega
  refine quasiM_le_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hstep i', ← hstep j', ← hy i', ← hy j']
    exact dist_le_orbitDiam y hik hib hjk hjb
  · rw [← hstep i', ← hy i', ← hy (i' + 1)]
    exact dist_le_orbitDiam y hik hib (by omega) hi1b
  · rw [← hstep j', ← hy j', ← hy (j' + 1)]
    exact dist_le_orbitDiam y hjk hjb (by omega) hj1b
  · rw [← hstep i', ← hy i', ← hy (j' + 1)]
    exact dist_le_orbitDiam y hik hib (by omega) hj1b
  · rw [← hstep j', ← hy j', ← hy (i' + 1)]
    exact dist_le_orbitDiam y hjk hjb (by omega) hi1b

private lemma orbitDiam_succ_le_ratComparison {X : Type*} [PseudoMetricSpace X]
    {f g sel : X → X} {x : ℕ → X} (hrec : ∀ n, x (n + 1) = sel (f (x n)))
    (hstep : ∀ n, f (x n) = g (x (n + 1)))
    (hcontr : ∀ a b : X, g a ≠ g b →
      dist (f a) (f b) ≤ quasiM f g a b / (quasiM f g a b + 1)) (k n : ℕ) :
    orbitDiam (fun i ↦ f (x i)) (k + 1) n ≤
      ratComparison (orbitDiam (fun i ↦ f (x i)) k (n + 1)) := by
  refine orbitDiam_le_iff.mpr fun i j hi₁ hi₂ hj₁ hj₂ ↦ ?_
  by_cases heq : g (x i) = g (x j)
  · rcases i with _ | i'
    · omega
    rcases j with _ | j'
    · omega
    have hfx : f (x i') = f (x j') := by rwa [hstep i', hstep j']
    have hxeq : x (i' + 1) = x (j' + 1) := by rw [hrec i', hrec j', hfx]
    rw [hxeq, dist_self]
    exact ratComparison_nonneg (orbitDiam_nonneg _ k (n + 1))
  · have hbound := hcontr (x i) (x j) heq
    have hm_le := picard_step_quasiM_le_orbitDiam hstep (fun _ ↦ rfl) hi₁ hi₂ hj₁ hj₂
    have hmono := isComparisonFunction_ratComparison.monotoneOn
      (quasiM_nonneg f g (x i) (x j)) (orbitDiam_nonneg _ k (n + 1)) hm_le
    rw [← ratComparison_apply] at hbound
    exact hbound.trans hmono

private lemma orbitDiam_zero_le {X : Type*} [PseudoMetricSpace X]
    {f g sel : X → X} {x : ℕ → X} (hrec : ∀ n, x (n + 1) = sel (f (x n)))
    (hstep : ∀ n, f (x n) = g (x (n + 1)))
    (hcontr : ∀ a b : X, g a ≠ g b →
      dist (f a) (f b) ≤ quasiM f g a b / (quasiM f g a b + 1)) (b : ℕ) :
    orbitDiam (fun i ↦ f (x i)) 0 b ≤ dist (f (x 0)) (f (x 1)) + 1 := by
  let y : ℕ → X := fun i ↦ f (x i)
  have h1_le : ∀ i j : ℕ, 1 ≤ i → i ≤ b → 1 ≤ j → j ≤ b → dist (y i) (y j) ≤ 1 := by
    intro i j hi₁ hi₂ hj₁ hj₂
    by_cases heq : g (x i) = g (x j)
    · rcases i with _ | i'
      · omega
      rcases j with _ | j'
      · omega
      have hfx : f (x i') = f (x j') := by rwa [hstep i', hstep j']
      have hxeq : x (i' + 1) = x (j' + 1) := by rw [hrec i', hrec j', hfx]
      dsimp only [y]
      rw [hxeq, dist_self]
      exact zero_le_one
    · have hbound := hcontr (x i) (x j) heq
      rw [← ratComparison_apply] at hbound
      exact hbound.trans (ratComparison_le_one (quasiM_nonneg f g (x i) (x j)))
  have h0_le : ∀ j : ℕ, j ≤ b → dist (y 0) (y j) ≤ dist (y 0) (y 1) + 1 := by
    intro j hj
    rcases j with _ | j'
    · rw [dist_self]; linarith [dist_nonneg (x := y 0) (y := y 1)]
    · rcases eq_or_ne j' 0 with rfl | hj0
      · linarith
      · have hj1 : 1 ≤ j' + 1 := Nat.succ_le_succ (Nat.zero_le _)
        have htri := dist_triangle (y 0) (y 1) (y (j' + 1))
        linarith [h1_le 1 (j' + 1) le_rfl (by omega) hj1 hj]
  refine orbitDiam_le_iff.mpr fun i j _ hi₂ _ hj₂ ↦ ?_
  rw [Nat.zero_add] at hi₂ hj₂
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · exact h0_le j hj₂
  · rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [dist_comm]; exact h0_le i hi₂
    · linarith [h1_le i j hipos hi₂ hjpos hj₂, dist_nonneg (x := y 0) (y := y 1)]

private lemma orbitDiam_iterate_le {X : Type*} [PseudoMetricSpace X]
    {f g sel : X → X} {x : ℕ → X} (hrec : ∀ n, x (n + 1) = sel (f (x n)))
    (hstep : ∀ n, f (x n) = g (x (n + 1)))
    (hcontr : ∀ a b : X, g a ≠ g b →
      dist (f a) (f b) ≤ quasiM f g a b / (quasiM f g a b + 1)) :
    ∀ k b : ℕ, k ≤ b →
      orbitDiam (fun i ↦ f (x i)) k (b - k) ≤
        (ratComparison^[k]) (dist (f (x 0)) (f (x 1)) + 1) := by
  intro k
  induction k with
  | zero =>
    intro b _
    simpa [Nat.sub_zero] using orbitDiam_zero_le hrec hstep hcontr b
  | succ m ih =>
    intro b hmb
    have hsucc : m + 1 ≤ b := hmb
    have hm_le : m ≤ b := Nat.le_of_succ_le hsucc
    have hbm : b - (m + 1) + 1 = b - m := by omega
    have hstep_diam := orbitDiam_succ_le_ratComparison hrec hstep hcontr m (b - (m + 1))
    rw [hbm] at hstep_diam
    have hmono := isComparisonFunction_ratComparison.monotoneOn
      (orbitDiam_nonneg _ m (b - m))
      (isComparisonFunction_ratComparison.iterate_nonneg m
        (by linarith [dist_nonneg (x := f (x 0)) (y := f (x 1))]))
      (ih b hm_le)
    rw [Function.iterate_succ_apply']
    exact hstep_diam.trans hmono

private lemma ratQuasi_picard_cauchy_or_coincidence {X : Type*} [MetricSpace X] (x₀ : X)
    {f g : X → X}
    (hcontr : ∀ x y : X, g x ≠ g y →
      dist (f x) (f y) ≤ quasiM f g x y / (quasiM f g x y + 1))
    (hsub : Set.range f ⊆ Set.range g) :
    (∃ v : X, Function.IsCoincidencePt f g v) ∨
      ∃ x : ℕ → X, (∀ n, f (x n) = g (x (n + 1))) ∧ CauchySeq (fun n ↦ f (x n)) ∧
        (∀ n, f (x n) ≠ f (x (n + 1))) := by
  classical
  let sel : X → X := fun w ↦
    if hw : w ∈ Set.range f then Classical.choose (hsub hw) else x₀
  have hgsel : ∀ w, g (sel (f w)) = f w := fun w ↦ by
    dsimp only [sel]
    split_ifs with hw
    · exact Classical.choose_spec (hsub hw)
    · exact False.elim (hw (Set.mem_range_self w))
  let x : ℕ → X := Nat.rec x₀ fun _ xk ↦ sel (f xk)
  have hrec : ∀ n, x (n + 1) = sel (f (x n)) := fun _ ↦ rfl
  have hstep_eq : ∀ n, f (x n) = g (x (n + 1)) := fun n ↦ (hgsel (x n)).symm
  let y : ℕ → X := fun n ↦ f (x n)
  by_cases hhit : ∃ n, y n = y (n + 1)
  · left
    obtain ⟨n, hn⟩ := hhit
    dsimp only [y] at hn
    exact ⟨x (n + 1), by rw [Function.isCoincidencePt_iff, ← hstep_eq n, hn]⟩
  · push Not at hhit
    have hy_cauchy : CauchySeq y := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      let M₀ : ℝ := dist (f (x 0)) (f (x 1)) + 1
      have hM₀ : 0 < M₀ := by linarith [dist_nonneg (x := f (x 0)) (y := f (x 1))]
      have htend := isComparisonFunction_ratComparison.tendsto_iterate_of_pos hM₀
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend ε hε
      refine ⟨K, fun p hp q hq ↦ ?_⟩
      have hK_lt : (ratComparison^[K]) M₀ < ε := by
        have hdist := hK K le_rfl
        have hnn : 0 ≤ (ratComparison^[K]) M₀ :=
          isComparisonFunction_ratComparison.iterate_nonneg K hM₀.le
        simpa [Real.dist_eq, abs_of_nonneg hnn] using hdist
      rcases le_total p q with hpq | hqp
      · have hd1 : dist (y p) (y q) ≤ orbitDiam y K (q - K) :=
          dist_le_orbitDiam y hp (by omega) hq (by omega)
        have hd2 := orbitDiam_iterate_le hrec hstep_eq hcontr K q hq
        exact lt_of_le_of_lt (hd1.trans hd2) hK_lt
      · have hd1 : dist (y p) (y q) ≤ orbitDiam y K (p - K) :=
          dist_le_orbitDiam y hp (by omega) hq (by omega)
        have hd2 := orbitDiam_iterate_le hrec hstep_eq hcontr K p hp
        exact lt_of_le_of_lt (hd1.trans hd2) hK_lt
    exact Or.inr ⟨x, hstep_eq, hy_cauchy, hhit⟩

private lemma exists_tendsto_of_isComplete_or_rat {X : Type*} [MetricSpace X] {f g : X → X}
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

private lemma coincidence_of_ratQuasi_seq {X : Type*} [MetricSpace X] {f g : X → X}
    (hcontr : ∀ x y : X, g x ≠ g y →
      dist (f x) (f y) ≤ quasiM f g x y / (quasiM f g x y + 1))
    {x : ℕ → X} {z : X} (hstep_eq : ∀ n, f (x n) = g (x (n + 1)))
    (hne : ∀ n, f (x n) ≠ f (x (n + 1)))
    (hy_lim : Tendsto (fun n ↦ f (x n)) atTop (𝓝 (g z))) :
    f z = g z := by
  classical
  by_contra hfzg
  have hL : 0 < dist (g z) (f z) := dist_pos.mpr (Ne.symm hfzg)
  let idx : ℕ → ℕ := fun n ↦ if g (x (n + 1)) ≠ g z then n + 1 else n + 2
  have hidx_pos : ∀ n, 1 ≤ idx n := fun n ↦ by dsimp only [idx]; split_ifs <;> omega
  have hidx_top : Tendsto idx atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by dsimp only [idx]; split_ifs <;> omega⟩
  have hidx_pred_top : Tendsto (fun n ↦ idx n - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by dsimp only [idx]; split_ifs <;> omega⟩
  have hidx_ne : ∀ n, g (x (idx n)) ≠ g z := fun n ↦ by
    dsimp only [idx]
    split_ifs with h
    · exact h
    · have hnot : g (x (n + 1)) = g z := by simpa using h
      intro h2
      apply hne n
      rw [hstep_eq n, hstep_eq (n + 1), hnot, h2]
  have hf_sel : Tendsto (fun n ↦ f (x (idx n))) atTop (𝓝 (g z)) := hy_lim.comp hidx_top
  have hg_sel : Tendsto (fun n ↦ g (x (idx n))) atTop (𝓝 (g z)) := by
    refine (hy_lim.comp hidx_pred_top).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hstep_eq (idx n - 1), Nat.sub_add_cancel (hidx_pos n)]
  have hqm_lim : Tendsto (fun n ↦ quasiM f g (x (idx n)) z) atTop (𝓝 (dist (g z) (f z))) := by
    have h1 : Tendsto (fun n ↦ dist (g (x (idx n))) (g z)) atTop (𝓝 0) := by
      simpa using hg_sel.dist (tendsto_const_nhds (x := g z))
    have h2 : Tendsto (fun n ↦ dist (g (x (idx n))) (f (x (idx n)))) atTop (𝓝 0) := by
      simpa using hg_sel.dist hf_sel
    have h3 : Tendsto (fun _ : ℕ ↦ dist (g z) (f z)) atTop (𝓝 (dist (g z) (f z))) :=
      tendsto_const_nhds
    have h4 : Tendsto (fun n ↦ dist (g (x (idx n))) (f z)) atTop (𝓝 (dist (g z) (f z))) :=
      hg_sel.dist (tendsto_const_nhds (x := f z))
    have h5 : Tendsto (fun n ↦ dist (g z) (f (x (idx n)))) atTop (𝓝 0) := by
      simpa [dist_self] using (tendsto_const_nhds (x := g z)).dist hf_sel
    have hmax := (h1.max h2).max (h3.max (h4.max h5))
    have hmax_eq : max (max (0 : ℝ) 0) (max (dist (g z) (f z)) (max (dist (g z) (f z)) 0)) =
        dist (g z) (f z) := by simp [hL.le]
    simpa [quasiM_apply, hmax_eq] using hmax
  have hlhs : Tendsto (fun n ↦ dist (f (x (idx n))) (f z)) atTop (𝓝 (dist (g z) (f z))) :=
    hf_sel.dist (tendsto_const_nhds (x := f z))
  have hrhs : Tendsto (fun n ↦ quasiM f g (x (idx n)) z / (quasiM f g (x (idx n)) z + 1))
      atTop (𝓝 (dist (g z) (f z) / (dist (g z) (f z) + 1))) :=
    hqm_lim.div (hqm_lim.add tendsto_const_nhds) (by linarith)
  have hle_lim : dist (g z) (f z) ≤ dist (g z) (f z) / (dist (g z) (f z) + 1) :=
    le_of_tendsto_of_tendsto hlhs hrhs
      (Eventually.of_forall fun n ↦ hcontr (x (idx n)) z (hidx_ne n))
  have hden : 0 < dist (g z) (f z) + 1 := by linarith
  have hmul := (le_div_iff₀ hden).mp hle_lim
  nlinarith

end RationalQuasiHelpers

section MainTheorem41

open Filter
open scoped Topology

/-- **Sharp Rational Quasi-Contraction Coincidence Theorem** (strengthened repair of Theorem 4.1
`TheoremThree3`): let $(X, d)$ be a nonempty metric space and $f, g : X \to X$ satisfy
$d(fx, fy) \le \frac{m(x, y)}{m(x, y) + 1}$ for all $x, y \in X$ with $gx \neq gy$,
$f(X) \subseteq g(X)$, and $g(X)$ or $f(X)$ complete. Then $f$ and $g$ have a unique point of
coincidence. -/
theorem existsUnique_isPointOfCoincidence_of_quasiRat_le
    {X : Type*} [MetricSpace X] [Nonempty X] {f g : X → X}
    (hcontr : ∀ x y : X, g x ≠ g y →
      dist (f x) (f y) ≤ quasiM f g x y / (quasiM f g x y + 1))
    (hsub : Set.range f ⊆ Set.range g)
    (hcomp : IsComplete (Set.range g) ∨ IsComplete (Set.range f)) :
    ∃! u : X, Function.IsPointOfCoincidence f g u := by
  have huniq : ∀ {u₁ u₂}, Function.IsPointOfCoincidence f g u₁ →
      Function.IsPointOfCoincidence f g u₂ → u₁ = u₂ := by
    intro u₁ u₂ hu₁ hu₂
    by_contra hne
    obtain ⟨v₁, hv₁f, hv₁g⟩ := hu₁
    obtain ⟨v₂, hv₂f, hv₂g⟩ := hu₂
    have hne_g : g v₁ ≠ g v₂ := by rwa [hv₁g, hv₂g]
    have hle := hcontr v₁ v₂ hne_g
    rw [quasiM_eq_dist_of_isCoincidencePt (hv₁f.trans hv₁g.symm) (hv₂f.trans hv₂g.symm),
      hv₁f, hv₂f, hv₁g, hv₂g] at hle
    have hpos : 0 < dist u₁ u₂ := dist_pos.mpr hne
    have hmul := (le_div_iff₀ (by linarith : 0 < dist u₁ u₂ + 1)).mp hle
    nlinarith
  rcases ratQuasi_picard_cauchy_or_coincidence (Classical.arbitrary X) hcontr hsub with
    ⟨v, hv⟩ | ⟨x, hstep_eq, hy_cauchy, hne⟩
  · exact ⟨f v, hv.isPointOfCoincidence_left, fun w hw ↦ huniq hw hv.isPointOfCoincidence_left⟩
  · obtain ⟨z, hz⟩ := exists_tendsto_of_isComplete_or_rat hsub hcomp
      (fun n ↦ Set.mem_range_self (x n)) hy_cauchy
    have hcoinc : Function.IsCoincidencePt f g z :=
      coincidence_of_ratQuasi_seq hcontr hstep_eq hne hz
    exact ⟨g z, hcoinc.isPointOfCoincidence_right,
      fun w hw ↦ huniq hw hcoinc.isPointOfCoincidence_right⟩

/-- **Theorem 4.1 (`TheoremThree3`, $C_G$-threshold form, repaired with $gx \neq gy$)**: if $f, g :
X \to X$ on a nonempty metric space satisfy $c_G \le \frac{m(x, y)}{m(x, y) + 1} - d(fx, fy) <
G(m(x, y), d(fx, fy))$ whenever $gx \neq gy$ for some $c_G \ge 0$, $f(X) \subseteq g(X)$, and
$g(X)$ or $f(X)$ is complete, then $f$ and $g$ admit a unique point of coincidence. -/
theorem existsUnique_isPointOfCoincidence_of_quasiRat_cClass
    {X : Type*} [MetricSpace X] [Nonempty X] {G : ℝ → ℝ → ℝ} {cG : ℝ} {f g : X → X}
    (hcG : 0 ≤ cG)
    (hcontr : ∀ x y : X, g x ≠ g y →
      cG ≤ quasiM f g x y / (quasiM f g x y + 1) - dist (f x) (f y) ∧
        quasiM f g x y / (quasiM f g x y + 1) - dist (f x) (f y) <
          G (quasiM f g x y) (dist (f x) (f y)))
    (hsub : Set.range f ⊆ Set.range g)
    (hcomp : IsComplete (Set.range g) ∨ IsComplete (Set.range f)) :
    ∃! u : X, Function.IsPointOfCoincidence f g u :=
  existsUnique_isPointOfCoincidence_of_quasiRat_le
    (fun x y hne ↦ by linarith [hcG, (hcontr x y hne).1]) hsub hcomp

/-- **Theorem 4.1 (`TheoremThree3`, modified property $C_G^m$ form, repaired with $gx \neq gy$)**:
if $G$ satisfies property $C_G^m$ (`HasModCGProperty G cG`), $f, g : X \to X$ satisfy `(4.1)` for
all $x, y \in X$ with $gx \neq gy$, $f(X) \subseteq g(X)$, $g(X)$ or $f(X)$ is complete, and the
limsup condition `(iii)` holds, then $f$ and $g$ admit a unique point of coincidence. -/
theorem existsUnique_isPointOfCoincidence_of_quasiRat_modCG
    {X : Type*} [MetricSpace X] [Nonempty X] {G : ℝ → ℝ → ℝ} {cG : ℝ} {f g : X → X}
    (hG : HasModCGProperty G cG)
    (hcontr : ∀ x y : X, g x ≠ g y →
      cG ≤ quasiM f g x y / (quasiM f g x y + 1) - dist (f x) (f y) ∧
        quasiM f g x y / (quasiM f g x y + 1) - dist (f x) (f y) <
          G (quasiM f g x y) (dist (f x) (f y)))
    (hsub : Set.range f ⊆ Set.range g)
    (hcomp : IsComplete (Set.range g) ∨ IsComplete (Set.range f))
    (hiii : ∀ t s : ℕ → ℝ, (∀ n, 0 < t n) → (∀ n, 0 < s n) →
      (∃ L > 0, Tendsto t atTop (𝓝 L) ∧ Tendsto s atTop (𝓝 L)) →
      (∀ n, t n < s n / (s n + 1)) →
      Filter.limsup (fun n ↦ ((s n / (s n + 1) - t n : ℝ) : EReal)) atTop < (cG : EReal)) :
    ∃! u : X, Function.IsPointOfCoincidence f g u := by
  have huniq : ∀ {u₁ u₂}, Function.IsPointOfCoincidence f g u₁ →
      Function.IsPointOfCoincidence f g u₂ → u₁ = u₂ := by
    intro u₁ u₂ hu₁ hu₂
    by_contra hne
    obtain ⟨v₁, hv₁f, hv₁g⟩ := hu₁
    obtain ⟨v₂, hv₂f, hv₂g⟩ := hu₂
    have hne_g : g v₁ ≠ g v₂ := by rwa [hv₁g, hv₂g]
    have hc := hcontr v₁ v₂ hne_g
    rw [quasiM_eq_dist_of_isCoincidencePt (hv₁f.trans hv₁g.symm) (hv₂f.trans hv₂g.symm),
      hv₁f, hv₂f, hv₁g, hv₂g] at hc
    have hself := hG.self_le (dist_nonneg (x := u₁) (y := u₂))
    linarith
  have hle_bound : ∀ x y : X, g x ≠ g y →
      dist (f x) (f y) ≤ quasiM f g x y / (quasiM f g x y + 1) := fun x y hne ↦ by
    have hgt : cG < G (quasiM f g x y) (dist (f x) (f y)) :=
      lt_of_le_of_lt (hcontr x y hne).1 (hcontr x y hne).2
    exact (hG.lt_div_of_gt (quasiM_nonneg f g x y) dist_nonneg hgt).le
  classical
  let x₀ := Classical.arbitrary X
  let sel : X → X := fun w ↦
    if hw : w ∈ Set.range f then Classical.choose (hsub hw) else x₀
  have hgsel : ∀ w, g (sel (f w)) = f w := fun w ↦ by
    dsimp only [sel]
    split_ifs with hw
    · exact Classical.choose_spec (hsub hw)
    · exact False.elim (hw (Set.mem_range_self w))
  let x : ℕ → X := Nat.rec x₀ fun _ xk ↦ sel (f xk)
  have hrec : ∀ n, x (n + 1) = sel (f (x n)) := fun _ ↦ rfl
  have hstep_eq : ∀ n, f (x n) = g (x (n + 1)) := fun n ↦ (hgsel (x n)).symm
  let y : ℕ → X := fun n ↦ f (x n)
  by_cases hhit : ∃ n, y n = y (n + 1)
  · obtain ⟨n, hn⟩ := hhit
    dsimp only [y] at hn
    have hcoinc : Function.IsCoincidencePt f g (x (n + 1)) := by
      rw [Function.isCoincidencePt_iff, ← hstep_eq n, hn]
    exact ⟨f (x (n + 1)), hcoinc.isPointOfCoincidence_left,
      fun w hw ↦ huniq hw hcoinc.isPointOfCoincidence_left⟩
  · push Not at hhit
    have hstep_zero : Tendsto (fun n ↦ dist (y n) (y (n + 1))) atTop (𝓝 0) := by
      let M₀ : ℝ := dist (y 0) (y 1) + 1
      have hM₀ : 0 < M₀ := by linarith [dist_nonneg (x := y 0) (y := y 1)]
      have hup : ∀ n, dist (y n) (y (n + 1)) ≤ (ratComparison^[n]) M₀ := fun n ↦ by
        have hdiam : dist (y n) (y (n + 1)) ≤ orbitDiam y n ((n + 1) - n) :=
          dist_le_orbitDiam y (k := n) (n := (n + 1) - n) (i := n) (j := n + 1)
            le_rfl (by omega) (by omega) (by omega)
        exact hdiam.trans (orbitDiam_iterate_le hrec hstep_eq hle_bound n (n + 1) (Nat.le_succ n))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (isComparisonFunction_ratComparison.tendsto_iterate_of_pos hM₀)
        (fun _ ↦ dist_nonneg) hup
    have hy_cauchy : CauchySeq y := by
      by_contra hnot
      obtain ⟨ε, hε, m, n, hm_mono, hn_mono, hinfo, hmn, hmn1, _, _, hm1n1'⟩ :=
        exists_subseq_five_dist_tendsto_of_not_cauchySeq hstep_zero hnot
      have hm_step : Tendsto (fun k ↦ dist (y (m k)) (y (m k + 1))) atTop (𝓝 0) :=
        hstep_zero.comp hm_mono.tendsto_atTop
      have hn_step : Tendsto (fun k ↦ dist (y (n k)) (y (n k + 1))) atTop (𝓝 0) :=
        hstep_zero.comp hn_mono.tendsto_atTop
      have hm1n0 : Tendsto (fun k ↦ dist (y (n k)) (y (m k + 1))) atTop (𝓝 ε) := by
        have hlow : Tendsto (fun k ↦ dist (y (m k)) (y (n k)) -
            dist (y (m k)) (y (m k + 1))) atTop (𝓝 ε) := by simpa using hmn.sub hm_step
        have hup : Tendsto (fun k ↦ dist (y (m k)) (y (n k)) +
            dist (y (m k)) (y (m k + 1))) atTop (𝓝 ε) := by simpa using hmn.add hm_step
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun k ↦ ?_) (fun k ↦ ?_)
        · have htri := dist_triangle (y (m k)) (y (m k + 1)) (y (n k))
          rw [dist_comm (y (m k + 1)) (y (n k))] at htri
          linarith
        · have htri := dist_triangle (y (n k)) (y (m k)) (y (m k + 1))
          rw [dist_comm (y (n k)) (y (m k))] at htri
          linarith
      have hqm_lim : Tendsto (fun k ↦ quasiM f g (x (m k + 1)) (x (n k + 1))) atTop (𝓝 ε) := by
        have h1' : Tendsto (fun k ↦ max (dist (g (x (m k + 1))) (g (x (n k + 1))))
            (dist (g (x (m k + 1))) (f (x (m k + 1))))) atTop (𝓝 ε) := by
          have hlim := hmn.max hm_step
          convert hlim using 1
          · ext k; simp only [y, hstep_eq]
          · simp [hε.le]
        have h3' : Tendsto (fun k ↦ max (dist (g (x (m k + 1))) (f (x (n k + 1))))
            (dist (g (x (n k + 1))) (f (x (m k + 1))))) atTop (𝓝 ε) := by
          have hlim := hmn1.max hm1n0
          convert hlim using 1
          · ext k; simp only [y, hstep_eq]
          · simp
        have h2' : Tendsto (fun k ↦ max (dist (g (x (n k + 1))) (f (x (n k + 1))))
            (max (dist (g (x (m k + 1))) (f (x (n k + 1))))
              (dist (g (x (n k + 1))) (f (x (m k + 1)))))) atTop (𝓝 ε) := by
          have hlim := hn_step.max h3'
          convert hlim using 1
          · ext k; simp only [y, hstep_eq]
          · simp [hε.le]
        have hlim := h1'.max h2'
        simpa [quasiM_apply] using hlim
      obtain ⟨N₂, hN₂⟩ :=
        eventually_atTop.mp (hm1n1'.eventually (Ioi_mem_nhds (half_lt_self hε)))
      let t : ℕ → ℝ := fun k ↦ dist (y (m (k + N₂) + 1)) (y (n (k + N₂) + 1))
      let s : ℕ → ℝ := fun k ↦ quasiM f g (x (m (k + N₂) + 1)) (x (n (k + N₂) + 1))
      have ht_pos : ∀ k, 0 < t k := fun k ↦
        lt_trans (half_pos hε) (hN₂ (k + N₂) (Nat.le_add_left _ _))
      have hs_pos : ∀ k, 0 < s k := fun k ↦ by
        have hge : ε ≤ s k := le_trans (hinfo (k + N₂)).2.2 (by
          simpa only [y, hstep_eq] using dist_le_quasiM f g (x (m (k + N₂) + 1))
            (x (n (k + N₂) + 1)))
        exact lt_of_lt_of_le hε hge
      have hc_sub : ∀ k, cG ≤ s k / (s k + 1) - t k ∧ t k < s k / (s k + 1) := fun k ↦ by
        have hne_g : g (x (m (k + N₂) + 1)) ≠ g (x (n (k + N₂) + 1)) := by
          intro heq
          have hdist0 : dist (y (m (k + N₂))) (y (n (k + N₂))) = 0 := by
            dsimp only [y]
            rw [hstep_eq, hstep_eq, heq, dist_self]
          linarith [(hinfo (k + N₂)).2.2]
        have hc := hcontr _ _ hne_g
        have hlt := hG.lt_div_of_gt (hs_pos k).le (ht_pos k).le (lt_of_le_of_lt hc.1 hc.2)
        exact ⟨hc.1, hlt⟩
      have hlim_neg := hiii t s ht_pos hs_pos
        ⟨ε, hε, (tendsto_add_atTop_iff_nat N₂).mpr hm1n1',
         (tendsto_add_atTop_iff_nat N₂).mpr hqm_lim⟩
        (fun k ↦ (hc_sub k).2)
      obtain ⟨b, hbc, hb_ev⟩ := ereal_limsup_lt_iff_exists_lt_eventually_le.mp hlim_neg
      obtain ⟨K, hK⟩ := eventually_atTop.mp hb_ev
      linarith [hK K le_rfl, (hc_sub K).1]
    obtain ⟨z, hz⟩ := exists_tendsto_of_isComplete_or_rat hsub hcomp
      (fun n ↦ Set.mem_range_self (x n)) hy_cauchy
    have hcoinc : Function.IsCoincidencePt f g z :=
      coincidence_of_ratQuasi_seq hle_bound hstep_eq hhit hz
    exact ⟨g z, hcoinc.isPointOfCoincidence_right,
      fun w hw ↦ huniq hw hcoinc.isPointOfCoincidence_right⟩

/-- **Formalization note (local coincidence failure)**: whenever $v \in X$ is a coincidence point
of $f$ and $g$ and $G(0, 0) \le c_G$ (in particular for any $G$ having property $C_G^m$ at $c_G$,
or any $C$-class function with $c_G \ge 0$), the unguarded rational quasi-contraction condition
`(4.1)` fails at $(v, v)$. -/
theorem not_unrestricted_rationalQuasi_at_coincidence {X : Type*} [PseudoMetricSpace X]
    {G : ℝ → ℝ → ℝ} {cG : ℝ} {f g : X → X} {v : X}
    (hG0 : G 0 0 ≤ cG) (hv : Function.IsCoincidencePt f g v) :
    ¬ (cG ≤ quasiM f g v v / (quasiM f g v v + 1) - dist (f v) (f v) ∧
        quasiM f g v v / (quasiM f g v v + 1) - dist (f v) (f v) <
          G (quasiM f g v v) (dist (f v) (f v))) := by
  rintro ⟨hle, hlt⟩
  simp only [quasiM_eq_dist_of_isCoincidencePt hv hv, dist_self, zero_div, sub_zero] at hle hlt
  linarith

/-- **Formalization note (universal vacuity of unguarded Theorem 4.1)**: on any pseudometric space,
the unguarded literal condition `(4.1)` for all $x, y \in X$ together with $G(0, 0) \le c_G$
precludes the existence of any coincidence point (so no conclusion asserting a coincidence point can
hold non-vacuously). -/
theorem not_exists_coincidence_of_unrestricted_rationalQuasi {X : Type*} [PseudoMetricSpace X]
    {G : ℝ → ℝ → ℝ} {cG : ℝ} {f g : X → X} (hG0 : G 0 0 ≤ cG)
    (hunr : ∀ x y : X,
      cG ≤ quasiM f g x y / (quasiM f g x y + 1) - dist (f x) (f y) ∧
        quasiM f g x y / (quasiM f g x y + 1) - dist (f x) (f y) <
          G (quasiM f g x y) (dist (f x) (f y))) :
    ¬ ∃ v : X, Function.IsCoincidencePt f g v := fun ⟨v, hv⟩ ↦
  not_unrestricted_rationalQuasi_at_coincidence hG0 hv (hunr v v)

end MainTheorem41

end Papers.arxiv_1708_05693
