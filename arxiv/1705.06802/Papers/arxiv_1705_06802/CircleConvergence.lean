module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Berriochoa, A. Cachafeiro, J. M. García
   Amor, "About Nodal systems for Lagrange interpolation on the circle", arXiv:1705.06802 (v1),
   https://arxiv.org/abs/1705.06802. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1705_06802.Defs

import PaperLib.Analysis.Approximation.Jackson.Direct
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Convergence of Laurent Lagrange Interpolation on the Unit Circle

Proofs of Jackson-type best uniform Laurent polynomial approximation on `Circle`, the $O(\sqrt{n})$
Lebesgue constant bound for admissible circle nodal systems, Theorem 2 on uniform convergence of
Laurent Lagrange interpolants for continuous functions with modulus of continuity `o(δ^{1/2})`,
and Theorem 1 together with Remark 1 for nodal systems formed by the `n`-th roots of unimodular
complex numbers.

## Main declarations

* `exists_laurentSpan_norm_sub_le`: Jackson uniform approximation bound in `laurentSpan p q` via
  `AddCircle.circleJacksonMean`.
* `theorem_2_laurent_lagrange_convergence`: Theorem 2, uniform convergence of
  `laurentLagrangeInterp (p n) (z n)` to `F` on `Circle`.
* `rotatedRootsOfUnity`, `isAdmissibleCircleNodes_rotatedRootsOfUnity`,
  `theorem_1_roots_of_unity_convergence`, `remark_1_roots_of_unity_littleO`: Theorem 1 and
  Remark 1 for `n`-th roots of unimodular numbers.

## Source correspondence

* `main.tex` (`arXiv:1705.06802v1`), Section 2:
  - Theorem 1: `theorem_1_roots_of_unity_convergence`.
  - Theorem 2: `exists_laurentSpan_norm_sub_le`, `theorem_2_laurent_lagrange_convergence`.
  - Remark 1 (`(i)` and `(ii)`): `isLittleOHalf_of_isBigOPower`,
    `remark_1_roots_of_unity_littleO`.
-/

@[expose] public section
noncomputable section

open Filter Finset MeasureTheory Metric Polynomial
open scoped Topology

namespace Papers.arxiv_1705_06802

/-! ### Jackson Approximation on `Circle` via `AddCircle (2 * Real.pi)` -/

private def homeomorphCircle'Cont : C(AddCircle (2 * Real.pi), Circle) :=
  ⟨AddCircle.homeomorphCircle', AddCircle.homeomorphCircle'.continuous⟩

private lemma norm_circleExp_sub_one_le (θ : ℝ) :
    ‖(Circle.exp θ : ℂ) - 1‖ ≤ |θ| := by
  refine nonneg_le_nonneg_of_sq_le_sq (abs_nonneg θ) ?_
  rw [← sq, ← sq, ← Complex.normSq_eq_norm_sq, Circle.coe_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.sub_im,
    Complex.add_im, Complex.mul_im, Complex.one_im]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at h2
    linarith
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h2 := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at h2
  have hpyth : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (θ / 2)
  have hsin_le : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
  have hid : (Real.cos θ + (Real.sin θ * 0 - 0 * 1) - 1) *
      (Real.cos θ + (Real.sin θ * 0 - 0 * 1) - 1) +
      (0 + (Real.sin θ * 1 + 0 * 0) - 0) * (0 + (Real.sin θ * 1 + 0 * 0) - 0) =
      4 * Real.sin (θ / 2) ^ 2 := by
    rw [hcos, hsin]
    linear_combination 4 * Real.sin (θ / 2) ^ 2 * hpyth
  rw [hid, sq_abs]
  linarith

private lemma norm_homeomorphCircle'_sub_le (u v : AddCircle (2 * Real.pi)) :
    ‖((AddCircle.homeomorphCircle' u : Circle) : ℂ) -
      ((AddCircle.homeomorphCircle' v : Circle) : ℂ)‖ ≤ dist u v := by
  have hFact : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  obtain ⟨θ, hθ_eq, hθ_abs⟩ := AddCircle.exists_coe_eq_and_abs_eq_norm (u - v)
  have hu_eq : u = v + (θ : AddCircle (2 * Real.pi)) := by
    rw [hθ_eq, add_sub_cancel]
  have hmul : ((AddCircle.homeomorphCircle' u : Circle) : ℂ) =
      ((AddCircle.homeomorphCircle' v : Circle) : ℂ) * (Circle.exp θ : ℂ) := by
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk'_surjective _ v
    have hv : v = (t : AddCircle (2 * Real.pi)) := ht.symm
    rw [hu_eq, hv, ← AddCircle.coe_add, AddCircle.homeomorphCircle'_apply_mk,
      AddCircle.homeomorphCircle'_apply_mk, Circle.exp_add, Circle.coe_mul]
  calc ‖((AddCircle.homeomorphCircle' u : Circle) : ℂ) -
          ((AddCircle.homeomorphCircle' v : Circle) : ℂ)‖
      = ‖((AddCircle.homeomorphCircle' v : Circle) : ℂ) * ((Circle.exp θ : ℂ) - 1)‖ := by
          rw [hmul]; ring_nf
    _ = ‖((AddCircle.homeomorphCircle' v : Circle) : ℂ)‖ * ‖(Circle.exp θ : ℂ) - 1‖ :=
          norm_mul _ _
    _ = ‖(Circle.exp θ : ℂ) - 1‖ := by rw [Circle.norm_coe, one_mul]
    _ ≤ |θ| := norm_circleExp_sub_one_le θ
    _ = dist u v := by rw [hθ_abs.1, dist_eq_norm]

private lemma circleModulus_nonneg (F : Circle → ℂ) (δ : ℝ) : 0 ≤ circleModulus F δ := by
  rw [circleModulus_def]
  exact Real.sSup_nonneg fun r hr ↦ by rcases hr with ⟨_, _, _, rfl⟩; exact norm_nonneg _

private lemma bddAbove_circleModulus (F : C(Circle, ℂ)) (δ : ℝ) :
    BddAbove { r : ℝ | ∃ z₁ z₂ : Circle, ‖(z₁ : ℂ) - (z₂ : ℂ)‖ < δ ∧ r = ‖F z₁ - F z₂‖ } := by
  refine ⟨2 * ‖F‖, ?_⟩
  rintro r ⟨z₁, z₂, _, rfl⟩
  calc ‖F z₁ - F z₂‖ ≤ ‖F z₁‖ + ‖F z₂‖ := norm_sub_le _ _
    _ ≤ ‖F‖ + ‖F‖ := add_le_add (F.norm_coe_le_norm z₁) (F.norm_coe_le_norm z₂)
    _ = 2 * ‖F‖ := (two_mul _).symm

private lemma circleModulus_mono (F : C(Circle, ℂ)) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    circleModulus F δ₁ ≤ circleModulus F δ₂ := by
  by_cases hemp : { r : ℝ | ∃ z₁ z₂ : Circle, ‖(z₁ : ℂ) - (z₂ : ℂ)‖ < δ₁ ∧
      r = ‖F z₁ - F z₂‖ }.Nonempty
  · exact csSup_le_csSup (bddAbove_circleModulus F δ₂) hemp
      fun r ⟨z₁, z₂, hlt, hr⟩ ↦ ⟨z₁, z₂, lt_of_lt_of_le hlt hδ, hr⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [circleModulus_def, hemp, Real.sSup_empty]
    exact circleModulus_nonneg F δ₂

private lemma supModulus_comp_homeomorphCircle'_le (F : C(Circle, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    AddCircle.supModulus (F.comp homeomorphCircle'Cont) δ ≤
      circleModulus F (2 * δ) := by
  rw [AddCircle.supModulus_def, max_eq_right hδ.le]
  refine Real.sSup_le ?_ (circleModulus_nonneg F (2 * δ))
  rintro _ ⟨⟨u, v⟩, huv, rfl⟩
  refine le_csSup (bddAbove_circleModulus F (2 * δ)) ?_
  refine ⟨AddCircle.homeomorphCircle' u, AddCircle.homeomorphCircle' v, ?_, rfl⟩
  exact lt_of_le_of_lt ((norm_homeomorphCircle'_sub_le u v).trans huv) (by linarith)

private lemma exists_laurentSpan_of_mem_trigPolySubspace {N : ℕ}
    {P : C(AddCircle (2 * Real.pi), ℂ)} (hP : P ∈ AddCircle.trigPolySubspace (2 * Real.pi) N) :
    ∃ L ∈ laurentSpan N N, ∀ u : AddCircle (2 * Real.pi),
      P u = evalCircle L (AddCircle.homeomorphCircle' u) := by
  rw [AddCircle.trigPolySubspace_def] at hP
  induction hP using Submodule.span_induction with
  | mem _ hk =>
    rcases hk with ⟨k, hk, rfl⟩
    rw [Finset.mem_coe, Finset.mem_Icc] at hk
    refine ⟨LaurentPolynomial.T k, T_mem_laurentSpan hk.1 hk.2, fun u ↦ ?_⟩
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk'_surjective _ u
    have hu : u = (t : AddCircle (2 * Real.pi)) := ht.symm
    rw [hu]
    change fourier k (t : AddCircle (2 * Real.pi)) = _
    rw [fourier_coe_apply, AddCircle.homeomorphCircle'_apply_mk, evalCircle_T,
      Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp [h2pi]
    push_cast
    ring
  | zero =>
    exact ⟨0, (laurentSpan N N).zero_mem, fun _ ↦ by simp⟩
  | add P₁ P₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨L₁, hL₁, heq₁⟩
    rcases ih₂ with ⟨L₂, hL₂, heq₂⟩
    exact ⟨L₁ + L₂, Submodule.add_mem _ hL₁ hL₂, fun u ↦ by simp [heq₁ u, heq₂ u]⟩
  | smul c P₁ _ ih₁ =>
    rcases ih₁ with ⟨L₁, hL₁, heq₁⟩
    exact ⟨LaurentPolynomial.C c * L₁,
      by rw [← LaurentPolynomial.smul_eq_C_mul]; exact Submodule.smul_mem _ _ hL₁,
      fun u ↦ by simp [heq₁ u]⟩

/-- **Jackson uniform approximation in `laurentSpan p q` on `Circle`**: whenever `1 ≤ min p q`,
there exists `T ∈ laurentSpan p q` approximating `F : C(Circle, ℂ)` uniformly within
`2 * circleModulus F (8 * Real.pi / min p q)`. -/
theorem exists_laurentSpan_norm_sub_le (F : C(Circle, ℂ)) {p q : ℕ} (hs : 1 ≤ min p q) :
    ∃ T ∈ laurentSpan p q, ∀ ζ : Circle,
      ‖F ζ - evalCircle T ζ‖ ≤ 2 * circleModulus F (8 * Real.pi / ((min p q : ℕ) : ℝ)) := by
  have hFact : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let s : ℕ := min p q
  let m : ℕ := s / 2 + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 (s / 2)
  let Ftilde : C(AddCircle (2 * Real.pi), ℂ) := F.comp homeomorphCircle'Cont
  let J := @AddCircle.circleJacksonMean (2 * Real.pi) hFact m Ftilde
  have hJ_mem : J ∈ AddCircle.trigPolySubspace (2 * Real.pi) s :=
    AddCircle.trigPolySubspace_mono (by omega : 2 * m - 2 ≤ s)
      (@AddCircle.circleJacksonMean_mem_trigPolySubspace (2 * Real.pi) hFact m hm Ftilde)
  obtain ⟨T, hT_mem, hT_eq⟩ := exists_laurentSpan_of_mem_trigPolySubspace hJ_mem
  refine ⟨T, laurentSpan_mono (Nat.min_le_left p q) (Nat.min_le_right p q) hT_mem, fun ζ ↦ ?_⟩
  let u : AddCircle (2 * Real.pi) := AddCircle.homeomorphCircle'.symm ζ
  have hu : AddCircle.homeomorphCircle' u = ζ := AddCircle.homeomorphCircle'.apply_symm_apply ζ
  have hpt : ‖F ζ - evalCircle T ζ‖ ≤ ‖Ftilde - J‖ := by
    have h1 : F ζ - evalCircle T ζ = (Ftilde - J) u := by
      change F ζ - evalCircle T ζ = F (AddCircle.homeomorphCircle' u) - J u
      rw [hu, hT_eq u, hu]
    rw [h1]
    exact (Ftilde - J).norm_coe_le_norm u
  have hjack := @AddCircle.norm_sub_circleJacksonMean_le_div (2 * Real.pi) hFact m hm Ftilde
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ_pos : 0 < 2 * Real.pi / (m : ℝ) := div_pos Real.two_pi_pos hm_pos
  have hmod := supModulus_comp_homeomorphCircle'_le F hδ_pos
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have h2m : (s : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show s ≤ 2 * m by omega)
  have hscale : 2 * (2 * Real.pi / (m : ℝ)) ≤ 8 * Real.pi / (s : ℝ) := by
    rw [show 2 * (2 * Real.pi / (m : ℝ)) = 4 * Real.pi / (m : ℝ) by ring,
      div_le_div_iff₀ hm_pos hs_pos]
    nlinarith [Real.pi_pos]
  have hc_le : 1 + 1 / Real.sqrt 2 ≤ 2 := by
    have hs2 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hdiv : 1 / Real.sqrt 2 ≤ 1 := (div_le_one (by positivity)).mpr hs2
    linarith
  have hres : ‖F ζ - evalCircle T ζ‖ ≤ 2 * circleModulus F (8 * Real.pi / (s : ℝ)) := by
    calc ‖F ζ - evalCircle T ζ‖
        ≤ ‖Ftilde - J‖ := hpt
      _ ≤ (1 + 1 / Real.sqrt 2) * AddCircle.supModulus Ftilde (2 * Real.pi / (m : ℝ)) := hjack
      _ ≤ 2 * AddCircle.supModulus Ftilde (2 * Real.pi / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hc_le (AddCircle.supModulus_nonneg _ _)
      _ ≤ 2 * circleModulus F (2 * (2 * Real.pi / (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hmod (by norm_num)
      _ ≤ 2 * circleModulus F (8 * Real.pi / (s : ℝ)) :=
            mul_le_mul_of_nonneg_left (circleModulus_mono F hscale) (by norm_num)
  exact hres

/-! ### Lebesgue Constant Bound and Theorem 2 -/

private lemma sq_sum_le_card_mul_sum_sq_fin {n : ℕ} (a : Fin n → ℝ) :
    (∑ j : Fin n, a j) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, (a j) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 =
      2 * ((n : ℝ) * ∑ j : Fin n, (a j) ^ 2 - (∑ j : Fin n, a j) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private lemma injective_of_admissible {z : ∀ n : ℕ, Fin n → Circle} {B L : ℝ}
    (hadm : IsAdmissibleCircleNodes z B L) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Function.Injective (z n) := by
  rcases hadm with ⟨hB, _, N₀, hN₀⟩
  refine ⟨max N₀ 1, fun n hn i j hij ↦ ?_⟩
  by_contra hne
  have hder_zero : (nodalPoly (z n)).derivative.eval (z n j : ℂ) = 0 := by
    rw [eval_derivative_nodalPoly_node]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
      (by rw [hij, sub_self])
  have hlb := (hN₀ n (le_of_max_le_left hn) (z n j)).1
  rw [hder_zero, norm_zero, zero_div] at hlb
  linarith

private lemma basis_bound_of_admissible {z : ∀ n : ℕ, Fin n → Circle} {B L : ℝ}
    (hadm : IsAdmissibleCircleNodes z B L) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : ℕ, ∀ ζ : Circle,
      ∑ j : Fin n, ‖evalCircle (laurentLagrangeBasis p (z n) j) ζ‖ ≤
        1 + (Real.sqrt L / B) * Real.sqrt (n : ℝ) := by
  rcases hadm with ⟨hB, hL, N₀, hN₀⟩
  obtain ⟨N₁, hN₁⟩ := injective_of_admissible ⟨hB, hL, N₀, hN₀⟩
  refine ⟨max N₀ N₁, fun n hn p ζ ↦ ?_⟩
  have hn_adm := hN₀ n (le_of_max_le_left hn)
  have hz_inj : Function.Injective (z n) := hN₁ n (le_of_max_le_right hn)
  by_cases hex : ∃ k : Fin n, ζ = z n k
  · rcases hex with ⟨k, rfl⟩
    have hsum1 : ∑ j : Fin n, ‖evalCircle (laurentLagrangeBasis p (z n) j) (z n k)‖ = 1 := by
      simp only [evalCircle_laurentLagrangeBasis_node p hz_inj]
      have hite : ∀ j : Fin n, ‖(if j = k then (1 : ℂ) else 0)‖ = if j = k then 1 else 0 :=
        fun j ↦ by split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum1]
    have hnonneg : 0 ≤ (Real.sqrt L / B) * Real.sqrt (n : ℝ) := by positivity
    linarith
  · push Not at hex
    have hterm : ∀ j : Fin n, ‖evalCircle (laurentLagrangeBasis p (z n) j) ζ‖ ≤
        (1 / (B * (n : ℝ))) * (‖(nodalPoly (z n)).eval (ζ : ℂ)‖ /
          ‖(ζ : ℂ) - (z n j : ℂ)‖) := fun j ↦ by
      rw [evalCircle_laurentLagrangeBasis_off_node p hz_inj j (hex j), norm_div, norm_mul,
        norm_mul, norm_mul, norm_pow, norm_pow, Circle.norm_coe, Circle.norm_coe,
        one_pow, one_mul, mul_one]
      have hn_pos : (0 : ℝ) < n := by
        rcases eq_or_ne n 0 with rfl | hne
        · exact Fin.elim0 j
        · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
      have hder_lb : B * (n : ℝ) ≤ ‖(nodalPoly (z n)).derivative.eval (z n j : ℂ)‖ :=
        (le_div_iff₀ hn_pos).mp (hn_adm (z n j)).1
      have hdiff_pos : 0 < ‖(ζ : ℂ) - (z n j : ℂ)‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hex j (Subtype.ext h))
      have hBn_pos : 0 < B * (n : ℝ) := mul_pos hB hn_pos
      calc ‖(nodalPoly (z n)).eval (ζ : ℂ)‖ /
              (‖(nodalPoly (z n)).derivative.eval (z n j : ℂ)‖ * ‖(ζ : ℂ) - (z n j : ℂ)‖)
          ≤ ‖(nodalPoly (z n)).eval (ζ : ℂ)‖ /
              ((B * (n : ℝ)) * ‖(ζ : ℂ) - (z n j : ℂ)‖) :=
            div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hBn_pos hdiff_pos)
              (mul_le_mul_of_nonneg_right hder_lb hdiff_pos.le)
        _ = (1 / (B * (n : ℝ))) * (‖(nodalPoly (z n)).eval (ζ : ℂ)‖ /
              ‖(ζ : ℂ) - (z n j : ℂ)‖) := by ring
    have hcs : ∑ j : Fin n, ‖(nodalPoly (z n)).eval (ζ : ℂ)‖ / ‖(ζ : ℂ) - (z n j : ℂ)‖ ≤
        Real.sqrt (n : ℝ) *
          Real.sqrt (∑ j : Fin n, (‖(nodalPoly (z n)).eval (ζ : ℂ)‖ /
            ‖(ζ : ℂ) - (z n j : ℂ)‖) ^ 2) := by
      have hsq := sq_sum_le_card_mul_sum_sq_fin
        (fun j : Fin n ↦ ‖(nodalPoly (z n)).eval (ζ : ℂ)‖ / ‖(ζ : ℂ) - (z n j : ℂ)‖)
      have hrhs : ((n : ℝ) * ∑ j : Fin n,
          (‖(nodalPoly (z n)).eval (ζ : ℂ)‖ / ‖(ζ : ℂ) - (z n j : ℂ)‖) ^ 2) =
          (Real.sqrt (n : ℝ) * Real.sqrt (∑ j : Fin n,
            (‖(nodalPoly (z n)).eval (ζ : ℂ)‖ / ‖(ζ : ℂ) - (z n j : ℂ)‖) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rw [hrhs] at hsq
      simpa only [sq] using
        nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)
    have hquad : ∑ j : Fin n, (‖(nodalPoly (z n)).eval (ζ : ℂ)‖ /
        ‖(ζ : ℂ) - (z n j : ℂ)‖) ^ 2 ≤ L * (n : ℝ) ^ 2 := by
      have hpull : ∑ j : Fin n, (‖(nodalPoly (z n)).eval (ζ : ℂ)‖ /
          ‖(ζ : ℂ) - (z n j : ℂ)‖) ^ 2 =
          ‖(nodalPoly (z n)).eval (ζ : ℂ)‖ ^ 2 *
            ∑ j : Fin n, 1 / ‖(ζ : ℂ) - (z n j : ℂ)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hpull]
      have h2 := (hn_adm ζ).2
      rcases eq_or_ne n 0 with rfl | hne
      · simp
      · have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
        have h3 : ‖(nodalPoly (z n)).eval (ζ : ℂ)‖ ^ 2 *
            (∑ j : Fin n, 1 / ‖(ζ : ℂ) - (z n j : ℂ)‖ ^ 2) / (n : ℝ) ^ 2 ≤ L := by
          simpa only [div_mul_eq_mul_div] using h2
        exact (div_le_iff₀ hn2_pos).mp h3
    calc ∑ j : Fin n, ‖evalCircle (laurentLagrangeBasis p (z n) j) ζ‖
        ≤ ∑ j : Fin n, (1 / (B * (n : ℝ))) *
            (‖(nodalPoly (z n)).eval (ζ : ℂ)‖ / ‖(ζ : ℂ) - (z n j : ℂ)‖) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (1 / (B * (n : ℝ))) * ∑ j : Fin n,
            ‖(nodalPoly (z n)).eval (ζ : ℂ)‖ / ‖(ζ : ℂ) - (z n j : ℂ)‖ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (B * (n : ℝ))) * (Real.sqrt (n : ℝ) *
            Real.sqrt (∑ j : Fin n, (‖(nodalPoly (z n)).eval (ζ : ℂ)‖ /
              ‖(ζ : ℂ) - (z n j : ℂ)‖) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ ≤ (1 / (B * (n : ℝ))) * (Real.sqrt (n : ℝ) * Real.sqrt (L * (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hquad) (Real.sqrt_nonneg _))
            (by positivity)
      _ = (Real.sqrt L / B) * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_mul hL.le, Real.sqrt_sq (Nat.cast_nonneg n)]
          rcases eq_or_ne n 0 with rfl | hne
          · simp
          · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
            field_simp [hB.ne', hn_ne]
      _ ≤ 1 + (Real.sqrt L / B) * Real.sqrt (n : ℝ) := le_add_of_nonneg_left zero_le_one

/-- **Theorem 2**: Let `F : C(Circle, ℂ)` satisfy `λ(F, δ) = o(δ^{1/2})` as
`δ → 0⁺`, let `p, q : ℕ → ℕ` satisfy `p n + q n = n - 1` for `n ≥ 2` and
`p n / (n - 1) → r ∈ (0, 1)`, and let `z` be an admissible sequence of circle nodal systems.
Then `L_{-p(n), q(n)}(F; ζ)` converges uniformly to `F(ζ)` on `Circle` as `n → ∞`. -/
theorem theorem_2_laurent_lagrange_convergence (F : C(Circle, ℂ))
    (hF : IsLittleOHalf (circleModulus F)) (p q : ℕ → ℕ)
    (hpq : ∀ n ≥ 2, p n + q n = n - 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hr_lim : Tendsto (fun n : ℕ ↦ (p n : ℝ) / ((n : ℝ) - 1)) atTop (nhds r))
    (z : ∀ n : ℕ, Fin n → Circle) {B L : ℝ} (hadm : IsAdmissibleCircleNodes z B L) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ ζ : Circle,
      ‖evalCircle (laurentLagrangeInterp (p n) (z n) (fun j ↦ F (z n j))) ζ - F ζ‖ < ε := by
  rcases hadm with ⟨hB, hL, N_adm, hN_adm⟩
  obtain ⟨N_inj, hN_inj⟩ := injective_of_admissible ⟨hB, hL, N_adm, hN_adm⟩
  obtain ⟨N_leb, hN_leb⟩ := basis_bound_of_admissible ⟨hB, hL, N_adm, hN_adm⟩
  let s : ℕ → ℕ := fun n ↦ min (p n) (q n)
  let ρ : ℝ := min r (1 - r)
  have hρ_pos : 0 < ρ := lt_min hr0 (sub_pos.mpr hr1)
  have hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ) / ((n : ℝ) - 1)) atTop (nhds (1 - r)) := by
    have hev : ∀ᶠ n : ℕ in atTop,
        (q n : ℝ) / ((n : ℝ) - 1) = 1 - (p n : ℝ) / ((n : ℝ) - 1) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hpq_n := hpq n hn
      have hn1 : 1 ≤ n := by omega
      have hn_sub : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hcast : (p n : ℝ) + (q n : ℝ) = (n : ℝ) - 1 := by
        have h1 : ((p n + q n : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hpq_n
        rwa [Nat.cast_add, Nat.cast_sub hn1, Nat.cast_one] at h1
      field_simp [hn_sub]
      linarith
    exact (tendsto_const_nhds.sub hr_lim).congr' (hev.mono fun _ h ↦ h.symm)
  have hs_ratio_lim : Tendsto (fun n : ℕ ↦ (s n : ℝ) / ((n : ℝ) - 1)) atTop (nhds ρ) := by
    have hev : ∀ᶠ n : ℕ in atTop,
        (s n : ℝ) / ((n : ℝ) - 1) =
          min ((p n : ℝ) / ((n : ℝ) - 1)) ((q n : ℝ) / ((n : ℝ) - 1)) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn_pos : 0 < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      dsimp only [s]
      rw [Nat.cast_min, min_div_div_right hn_pos.le]
    exact (hr_lim.min hq_lim).congr' (hev.mono fun _ h ↦ h.symm)
  have hs_large : ∃ N_s : ℕ, ∀ n ≥ N_s,
      1 ≤ s n ∧ ρ / 2 ≤ (s n : ℝ) / ((n : ℝ) - 1) := by
    have hev1 : ∀ᶠ n : ℕ in atTop, ρ / 2 ≤ (s n : ℝ) / ((n : ℝ) - 1) :=
      (hs_ratio_lim.eventually (Ici_mem_nhds (half_lt_self hρ_pos)))
    have hev2 : ∀ᶠ n : ℕ in atTop, 2 ≤ n := Filter.eventually_ge_atTop 2
    obtain ⟨N_s, hNs⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
    refine ⟨N_s, fun n hn ↦ ?_⟩
    obtain ⟨hratio, hn2⟩ := hNs n hn
    have hn1_pos : 0 < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hs_pos : (0 : ℝ) < s n := by
      have : 0 < (ρ / 2) * ((n : ℝ) - 1) := mul_pos (half_pos hρ_pos) hn1_pos
      have : (ρ / 2) * ((n : ℝ) - 1) ≤ (s n : ℝ) := (le_div_iff₀ hn1_pos).mp hratio
      linarith
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp hs_pos.ne'), hratio⟩
  obtain ⟨N_s, hN_s⟩ := hs_large
  have hδ_tendsto : Tendsto (fun n : ℕ ↦ 8 * Real.pi / (s n : ℝ))
      atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hs_inf : Tendsto (fun n : ℕ ↦ (s n : ℝ)) atTop atTop := by
        refine Filter.tendsto_atTop.mpr fun M ↦ ?_
        obtain ⟨N_m, hNm⟩ := Filter.eventually_atTop.mp
          ((tendsto_natCast_atTop_atTop.atTop_add
            (tendsto_const_nhds (x := (-1 : ℝ)))).eventually_ge_atTop (max 1 (2 * M / ρ)))
        refine Filter.eventually_atTop.mpr ⟨max N_s N_m, fun n hn ↦ ?_⟩
        obtain ⟨_, hratio⟩ := hN_s n (le_of_max_le_left hn)
        have hM := hNm n (le_of_max_le_right hn)
        have hn1_pos : 0 < (n : ℝ) - 1 := by linarith [(le_max_left 1 (2 * M / ρ)).trans hM]
        have hs_ge : (ρ / 2) * ((n : ℝ) - 1) ≤ (s n : ℝ) := (le_div_iff₀ hn1_pos).mp hratio
        have h2M : 2 * M / ρ ≤ (n : ℝ) - 1 := (le_max_right 1 (2 * M / ρ)).trans hM
        calc M = (ρ / 2) * (2 * M / ρ) := by field_simp [hρ_pos.ne']
          _ ≤ (ρ / 2) * ((n : ℝ) - 1) := mul_le_mul_of_nonneg_left h2M (by positivity)
          _ ≤ (s n : ℝ) := hs_ge
      simpa using tendsto_const_nhds.div_atTop hs_inf
    · filter_upwards [Filter.eventually_ge_atTop N_s] with n hn
      have hs1 : (1 : ℝ) ≤ s n := by exact_mod_cast (hN_s n hn).1
      exact Set.mem_Ioi.mpr (div_pos (by positivity) (by linarith))
  have hlittle : Tendsto (fun n : ℕ ↦
      circleModulus F (8 * Real.pi / (s n : ℝ)) /
        (8 * Real.pi / (s n : ℝ)) ^ ((1 : ℝ) / 2)) atTop (nhds 0) := by
    have hcomp := hF.tendsto_div_nhds_zero.comp hδ_tendsto
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N_s] with n _
    dsimp only [Function.comp_apply]
  let C_const : ℝ := 4 * Real.sqrt (8 * Real.pi) / Real.sqrt (ρ / 2) *
    (1 + Real.sqrt L / B)
  have hC_pos : 0 < C_const := by positivity
  intro ε hε
  obtain ⟨N_eps, hNeps⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hlittle) (ε / C_const) (div_pos hε hC_pos))
  let N_base : ℕ := max (max N_inj N_leb) (max N_s 2)
  refine ⟨max N_base N_eps, fun n hn ζ ↦ ?_⟩
  have hbase : N_base ≤ n := le_trans (le_max_left N_base N_eps) hn
  have hbase1 : max N_inj N_leb ≤ n := le_trans (le_max_left _ _) hbase
  have hbase2 : max N_s 2 ≤ n := le_trans (le_max_right _ _) hbase
  have hn_inj : Function.Injective (z n) := hN_inj n (le_trans (le_max_left _ _) hbase1)
  have hn_leb := hN_leb n (le_trans (le_max_right _ _) hbase1) (p n)
  obtain ⟨hs1, hratio⟩ := hN_s n (le_trans (le_max_left _ _) hbase2)
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hbase2
  have hn_eps := hNeps n (le_trans (le_max_right N_base N_eps) hn)
  obtain ⟨T, hT_mem, hT_approx⟩ := exists_laurentSpan_norm_sub_le F hs1
  have hT_repro : laurentLagrangeInterp (p n) (z n) (fun j ↦ evalCircle T (z n j)) = T :=
    laurentLagrangeInterp_eq_of_mem_laurentSpan (by omega) (hpq n hn2) hn_inj hT_mem
  have hdiff_eq : evalCircle (laurentLagrangeInterp (p n) (z n) (fun j ↦ F (z n j))) ζ - F ζ =
      (evalCircle T ζ - F ζ) +
        ∑ j : Fin n, evalCircle (laurentLagrangeBasis (p n) (z n) j) ζ *
          (F (z n j) - evalCircle T (z n j)) := by
    have h1 : evalCircle (laurentLagrangeInterp (p n) (z n) (fun j ↦ F (z n j))) ζ -
        evalCircle T ζ =
        ∑ j : Fin n, evalCircle (laurentLagrangeBasis (p n) (z n) j) ζ *
          (F (z n j) - evalCircle T (z n j)) := by
      conv_lhs => rw [← hT_repro]
      rw [evalCircle_laurentLagrangeInterp_eq_sum, evalCircle_laurentLagrangeInterp_eq_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    calc evalCircle (laurentLagrangeInterp (p n) (z n) (fun j ↦ F (z n j))) ζ - F ζ
        = (evalCircle T ζ - F ζ) +
            (evalCircle (laurentLagrangeInterp (p n) (z n) (fun j ↦ F (z n j))) ζ -
              evalCircle T ζ) := by ring
      _ = (evalCircle T ζ - F ζ) +
            ∑ j : Fin n, evalCircle (laurentLagrangeBasis (p n) (z n) j) ζ *
              (F (z n j) - evalCircle T (z n j)) := by rw [h1]
  let E_n : ℝ := 2 * circleModulus F (8 * Real.pi / (s n : ℝ))
  have hE_nonneg : 0 ≤ E_n := mul_nonneg (by norm_num) (circleModulus_nonneg F _)
  have hT_approx' : ∀ w : Circle, ‖F w - evalCircle T w‖ ≤ E_n := hT_approx
  have htri : ‖evalCircle (laurentLagrangeInterp (p n) (z n) (fun j ↦ F (z n j))) ζ - F ζ‖ ≤
      E_n * (1 + (1 + (Real.sqrt L / B) * Real.sqrt (n : ℝ))) := by
    rw [hdiff_eq]
    have hsum_le : ‖∑ j : Fin n, evalCircle (laurentLagrangeBasis (p n) (z n) j) ζ *
        (F (z n j) - evalCircle T (z n j))‖ ≤
        E_n * (1 + (Real.sqrt L / B) * Real.sqrt (n : ℝ)) := by
      calc ‖∑ j : Fin n, evalCircle (laurentLagrangeBasis (p n) (z n) j) ζ *
              (F (z n j) - evalCircle T (z n j))‖
          ≤ ∑ j : Fin n, ‖evalCircle (laurentLagrangeBasis (p n) (z n) j) ζ *
              (F (z n j) - evalCircle T (z n j))‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin n, ‖evalCircle (laurentLagrangeBasis (p n) (z n) j) ζ‖ * E_n := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hT_approx' (z n j)) (norm_nonneg _)
        _ = E_n * ∑ j : Fin n, ‖evalCircle (laurentLagrangeBasis (p n) (z n) j) ζ‖ := by
              rw [← Finset.sum_mul, mul_comm]
        _ ≤ E_n * (1 + (Real.sqrt L / B) * Real.sqrt (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (hn_leb ζ) hE_nonneg
    calc ‖(evalCircle T ζ - F ζ) +
            ∑ j : Fin n, evalCircle (laurentLagrangeBasis (p n) (z n) j) ζ *
              (F (z n j) - evalCircle T (z n j))‖
        ≤ ‖evalCircle T ζ - F ζ‖ +
            ‖∑ j : Fin n, evalCircle (laurentLagrangeBasis (p n) (z n) j) ζ *
              (F (z n j) - evalCircle T (z n j))‖ := norm_add_le _ _
      _ ≤ E_n + E_n * (1 + (Real.sqrt L / B) * Real.sqrt (n : ℝ)) := by
            rw [norm_sub_rev]
            exact add_le_add (hT_approx' ζ) hsum_le
      _ = E_n * (1 + (1 + (Real.sqrt L / B) * Real.sqrt (n : ℝ))) := by ring
  have hs_real1 : (1 : ℝ) ≤ s n := by exact_mod_cast hs1
  have hn_real2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hδ_pos : 0 < 8 * Real.pi / (s n : ℝ) := div_pos (by positivity) (by linarith)
  have hsqrt_rel : 2 * Real.sqrt (8 * Real.pi / (s n : ℝ)) *
      (2 + (Real.sqrt L / B) * Real.sqrt (n : ℝ)) ≤ C_const := by
    have h1 : Real.sqrt (8 * Real.pi / (s n : ℝ)) =
        Real.sqrt (8 * Real.pi) / Real.sqrt (s n : ℝ) :=
      Real.sqrt_div (by positivity) _
    have hs_lb : Real.sqrt (ρ / 2) * Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (s n : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt ((le_div_iff₀ (by linarith)).mp hratio)
    have h2 : 2 + (Real.sqrt L / B) * Real.sqrt (n : ℝ) ≤
        2 * (1 + Real.sqrt L / B) * Real.sqrt ((n : ℝ) - 1) := by
      have hn_le_2sub : Real.sqrt (n : ℝ) ≤ Real.sqrt 2 * Real.sqrt ((n : ℝ) - 1) := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by linarith)
      have h1_le_sub : 1 ≤ Real.sqrt ((n : ℝ) - 1) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt ((n : ℝ) - 1) := Real.sqrt_le_sqrt (by linarith)
      have hs2_le2 : Real.sqrt 2 ≤ 2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      have hc_nonneg : 0 ≤ Real.sqrt L / B := div_nonneg (Real.sqrt_nonneg L) hB.le
      have hterm2 : (Real.sqrt L / B) * Real.sqrt (n : ℝ) ≤
          2 * (Real.sqrt L / B) * Real.sqrt ((n : ℝ) - 1) := by
        calc (Real.sqrt L / B) * Real.sqrt (n : ℝ)
            ≤ (Real.sqrt L / B) * (Real.sqrt 2 * Real.sqrt ((n : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left hn_le_2sub hc_nonneg
          _ ≤ (Real.sqrt L / B) * (2 * Real.sqrt ((n : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hs2_le2 (Real.sqrt_nonneg _)) hc_nonneg
          _ = 2 * (Real.sqrt L / B) * Real.sqrt ((n : ℝ) - 1) := by ring
      linarith
    rw [h1]
    have hden_pos : 0 < Real.sqrt (ρ / 2) * Real.sqrt ((n : ℝ) - 1) :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by linarith))
    have hdiv_le : Real.sqrt (8 * Real.pi) / Real.sqrt (s n : ℝ) ≤
        Real.sqrt (8 * Real.pi) / (Real.sqrt (ρ / 2) * Real.sqrt ((n : ℝ) - 1)) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hden_pos hs_lb
    calc 2 * (Real.sqrt (8 * Real.pi) / Real.sqrt (s n : ℝ)) *
            (2 + (Real.sqrt L / B) * Real.sqrt (n : ℝ))
        ≤ 2 * (Real.sqrt (8 * Real.pi) / (Real.sqrt (ρ / 2) * Real.sqrt ((n : ℝ) - 1))) *
            (2 * (1 + Real.sqrt L / B) * Real.sqrt ((n : ℝ) - 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le zero_le_two) h2
            (by positivity) (by positivity)
      _ = C_const := by
          dsimp only [C_const]
          have hsub_ne : Real.sqrt ((n : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
          field_simp [hsub_ne]
          ring
  have hq_lt : circleModulus F (8 * Real.pi / (s n : ℝ)) /
      (8 * Real.pi / (s n : ℝ)) ^ ((1 : ℝ) / 2) < ε / C_const := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (circleModulus_nonneg F _)
      (Real.rpow_nonneg hδ_pos.le _))] at hn_eps
    exact hn_eps
  have hE_eq : E_n = (circleModulus F (8 * Real.pi / (s n : ℝ)) /
      (8 * Real.pi / (s n : ℝ)) ^ ((1 : ℝ) / 2)) *
      (2 * Real.sqrt (8 * Real.pi / (s n : ℝ))) := by
    dsimp only [E_n]
    rw [Real.sqrt_eq_rpow]
    have hrpow_ne : (8 * Real.pi / (s n : ℝ)) ^ ((1 : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hδ_pos _).ne'
    field_simp [hrpow_ne]
  calc ‖evalCircle (laurentLagrangeInterp (p n) (z n) (fun j ↦ F (z n j))) ζ - F ζ‖
      ≤ E_n * (1 + (1 + (Real.sqrt L / B) * Real.sqrt (n : ℝ))) := htri
    _ = (circleModulus F (8 * Real.pi / (s n : ℝ)) /
          (8 * Real.pi / (s n : ℝ)) ^ ((1 : ℝ) / 2)) *
          (2 * Real.sqrt (8 * Real.pi / (s n : ℝ)) *
            (2 + (Real.sqrt L / B) * Real.sqrt (n : ℝ))) := by
          rw [hE_eq]; ring
    _ ≤ (circleModulus F (8 * Real.pi / (s n : ℝ)) /
          (8 * Real.pi / (s n : ℝ)) ^ ((1 : ℝ) / 2)) * C_const :=
          mul_le_mul_of_nonneg_left hsqrt_rel (div_nonneg (circleModulus_nonneg F _)
            (Real.rpow_nonneg hδ_pos.le _))
    _ < (ε / C_const) * C_const := mul_lt_mul_of_pos_right hq_lt hC_pos
    _ = ε := div_mul_cancel₀ ε hC_pos.ne'

/-! ### Theorem 1 and Remark 1: Rotated Roots of Unity -/

/-- The `j`-th `n`-th root of `τ : Circle`, given by
`Circle.exp ((Complex.arg (τ : ℂ) + 2 * π * j) / n)` (`1` when `n = 0`). -/
def rotatedRootsOfUnity (τ : Circle) (n : ℕ) (j : Fin n) : Circle :=
  Circle.exp ((Complex.arg (τ : ℂ) + 2 * Real.pi * (j : ℝ)) / (n : ℝ))

/-- Definitional unfolding of `rotatedRootsOfUnity`. -/
theorem rotatedRootsOfUnity_def (τ : Circle) (n : ℕ) (j : Fin n) :
    rotatedRootsOfUnity τ n j =
      Circle.exp ((Complex.arg (τ : ℂ) + 2 * Real.pi * (j : ℝ)) / (n : ℝ)) :=
  rfl

/-- Each `rotatedRootsOfUnity τ n j` satisfies `(z_j)^n = τ` for `1 ≤ n`. -/
theorem rotatedRootsOfUnity_pow (τ : Circle) {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    (rotatedRootsOfUnity τ n j : ℂ) ^ n = (τ : ℂ) := by
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [rotatedRootsOfUnity_def, Circle.coe_exp, ← Complex.exp_nat_mul]
  have harg : (n : ℂ) *
      (((Complex.arg (τ : ℂ) + 2 * Real.pi * ((j : ℕ) : ℝ)) / (n : ℝ) : ℝ) : ℂ) * Complex.I =
      (Complex.arg (τ : ℂ) : ℂ) * Complex.I + (j : ℕ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hn_ne]
  rw [← mul_assoc, harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I,
    one_pow, mul_one]
  exact congrArg ((↑) : Circle → ℂ) (Circle.exp_arg τ)

/-- The `n`-th roots of `τ : Circle` are pairwise distinct for `1 ≤ n`. -/
theorem rotatedRootsOfUnity_injective (τ : Circle) {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (rotatedRootsOfUnity τ n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  intro i j hij
  rcases Circle.exp_eq_exp.mp hij with ⟨m, hm⟩
  have hm' : 2 * Real.pi * (i : ℝ) = 2 * Real.pi * (j : ℝ) + (m : ℝ) * (2 * Real.pi) * (n : ℝ) := by
    have := congrArg (fun x ↦ x * (n : ℝ)) hm
    field_simp [hn_pos.ne'] at this
    linarith [show (m : ℝ) * (2 * Real.pi) * (n : ℝ) = 2 * Real.pi * (n : ℝ) * (m : ℝ) by ring]
  have hm_int : (i : ℤ) = (j : ℤ) + m * (n : ℤ) := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hreal : ((i : ℤ) : ℝ) = ((j : ℤ) + m * (n : ℤ) : ℝ) := by
      push_cast
      exact mul_left_cancel₀ hpi (by linarith)
    exact_mod_cast hreal
  have hi_lt : (i : ℤ) < (n : ℤ) := by exact_mod_cast i.2
  have hj_lt : (j : ℤ) < (n : ℤ) := by exact_mod_cast j.2
  have hm0 : m = 0 := by nlinarith [i.1.zero_le, j.1.zero_le]
  subst hm0
  ext
  omega

/-- For `1 ≤ n`, the nodal polynomial of `rotatedRootsOfUnity τ n` is `X ^ n - C (τ : ℂ)`. -/
theorem nodalPoly_rotatedRootsOfUnity (τ : Circle) {n : ℕ} (hn : 1 ≤ n) :
    nodalPoly (rotatedRootsOfUnity τ n) = X ^ n - C (τ : ℂ) := by
  have hdiff_deg : (nodalPoly (rotatedRootsOfUnity τ n) - (X ^ n - C (τ : ℂ))).natDegree < n := by
    have hmon1 : (nodalPoly (rotatedRootsOfUnity τ n)).Monic := monic_nodalPoly _
    have hmon2 : (X ^ n - C (τ : ℂ) : ℂ[X]).Monic := monic_X_pow_sub_C _ (by omega)
    have hdeg1 : (nodalPoly (rotatedRootsOfUnity τ n)).degree = (n : WithBot ℕ) := by
      rw [degree_eq_natDegree hmon1.ne_zero, natDegree_nodalPoly]
    have hdeg2 : (X ^ n - C (τ : ℂ) : ℂ[X]).degree = (n : WithBot ℕ) := by
      rw [degree_eq_natDegree hmon2.ne_zero, natDegree_X_pow_sub_C]
    have hlt := degree_sub_lt_left (hdeg1.trans hdeg2.symm) hmon1.ne_zero
      (hmon1.leadingCoeff.trans hmon2.leadingCoeff.symm)
    rw [hdeg1] at hlt
    by_cases h0 : nodalPoly (rotatedRootsOfUnity τ n) - (X ^ n - C (τ : ℂ)) = 0
    · rw [h0, natDegree_zero]; omega
    · rw [degree_eq_natDegree h0] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  have hdiff_zero : nodalPoly (rotatedRootsOfUnity τ n) - (X ^ n - C (τ : ℂ)) = 0 := by
    by_contra hne
    have hinj := rotatedRootsOfUnity_injective τ hn
    have hinj_c : Set.InjOn (fun j : Fin n ↦ (rotatedRootsOfUnity τ n j : ℂ))
        ((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
      fun a _ b _ h ↦ hinj (Subtype.ext h)
    have hcard : n ≤ (nodalPoly (rotatedRootsOfUnity τ n) - (X ^ n - C (τ : ℂ))).roots.card := by
      have hsub : Finset.univ.image (fun j : Fin n ↦ (rotatedRootsOfUnity τ n j : ℂ)) ⊆
          (nodalPoly (rotatedRootsOfUnity τ n) - (X ^ n - C (τ : ℂ))).roots.toFinset := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
        rw [Multiset.mem_toFinset]
        refine Polynomial.mem_roots'.mpr ⟨hne, ?_⟩
        rw [Polynomial.IsRoot, eval_sub, eval_nodalPoly,
          Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _), zero_sub,
          eval_sub, eval_pow, eval_X, eval_C, rotatedRootsOfUnity_pow τ hn j, sub_self,
          neg_zero]
      have h1 : n = (Finset.univ.image (fun j : Fin n ↦ (rotatedRootsOfUnity τ n j : ℂ))).card :=
        (Finset.card_fin n).symm.trans (Finset.card_image_of_injOn hinj_c).symm
      have h2 := (Finset.card_le_card hsub).trans
        (Multiset.toFinset_card_le
          (nodalPoly (rotatedRootsOfUnity τ n) - (X ^ n - C (τ : ℂ))).roots)
      linarith
    have hge := hcard.trans (Polynomial.card_roots' _)
    omega
  exact sub_eq_zero.mp hdiff_zero

/-- Any sequence of rotated `n`-th roots of unity `z n = rotatedRootsOfUnity (τ n) n` is
admissible with constants `B = 1` and `L = 1`. -/
theorem isAdmissibleCircleNodes_rotatedRootsOfUnity (τ : ℕ → Circle) :
    IsAdmissibleCircleNodes (fun n ↦ rotatedRootsOfUnity (τ n) n) 1 1 := by
  refine ⟨zero_lt_one, zero_lt_one, 1, fun n hn ζ ↦ ⟨?_, ?_⟩⟩
  · have hnod := nodalPoly_rotatedRootsOfUnity (τ n) hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [hnod, derivative_sub, derivative_X_pow, derivative_C, Circle.norm_coe, div_self hn_ne]
  · have hnod := nodalPoly_rotatedRootsOfUnity (τ n) hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    by_cases hex : ∃ k : Fin n, ζ = rotatedRootsOfUnity (τ n) n k
    · rcases hex with ⟨k, rfl⟩
      rw [hnod, eval_sub, eval_pow, eval_X, eval_C, rotatedRootsOfUnity_pow (τ n) hn k,
        sub_self, norm_zero, sq, zero_mul, zero_div, zero_mul]
      exact zero_le_one
    · push Not at hex
      have hterm_eq : ∀ j : Fin n,
          ‖(nodalPoly (rotatedRootsOfUnity (τ n) n)).eval (ζ : ℂ)‖ ^ 2 /
            ‖(ζ : ℂ) - (rotatedRootsOfUnity (τ n) n j : ℂ)‖ ^ 2 =
          ‖∑ k ∈ Finset.range n,
            ((ζ : ℂ) * (rotatedRootsOfUnity (τ n) n j : ℂ)⁻¹) ^ k‖ ^ 2 := fun j ↦ by
        let w : ℂ := (ζ : ℂ)
        let zj : ℂ := (rotatedRootsOfUnity (τ n) n j : ℂ)
        have hzj_ne : zj ≠ 0 := (rotatedRootsOfUnity (τ n) n j).coe_ne_zero
        have hw_sub : w - zj ≠ 0 := sub_ne_zero.mpr fun h ↦ hex j (Subtype.ext h)
        have hgeom : (w - zj) *
            (zj ^ (n - 1) * ∑ k ∈ Finset.range n, (w * zj⁻¹) ^ k) = w ^ n - zj ^ n := by
          have h1 : zj ^ (n - 1) * ∑ k ∈ Finset.range n, (w * zj⁻¹) ^ k =
              ∑ k ∈ Finset.range n, w ^ k * zj ^ (n - 1 - k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_lt : k < n := Finset.mem_range.mp hk
            rw [mul_pow, inv_pow, ← zpow_natCast zj, ← zpow_natCast zj, ← zpow_neg,
              ← zpow_natCast zj]
            calc zj ^ ((n - 1 : ℕ) : ℤ) * (w ^ k * zj ^ (-(k : ℤ)))
                = w ^ k * (zj ^ ((n - 1 : ℕ) : ℤ) * zj ^ (-(k : ℤ))) := by ring
              _ = w ^ k * zj ^ (((n - 1 : ℕ) : ℤ) + -(k : ℤ)) := by rw [← zpow_add₀ hzj_ne]
              _ = w ^ k * zj ^ (((n - 1 - k : ℕ) : ℤ)) := by congr 2; omega
          rw [h1, mul_comm]
          exact geom_sum₂_mul w zj n
        have hW_eval : (nodalPoly (rotatedRootsOfUnity (τ n) n)).eval w = w ^ n - zj ^ n := by
          rw [hnod, eval_sub, eval_pow, eval_X, eval_C, rotatedRootsOfUnity_pow (τ n) hn j]
        have hratio : w ^ n - zj ^ n =
            (w - zj) * (zj ^ (n - 1) * ∑ k ∈ Finset.range n, (w * zj⁻¹) ^ k) := hgeom.symm
        rw [hW_eval, hratio, norm_mul, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul,
          mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_sub))]
      have horth : ∑ j : Fin n,
          ‖∑ k ∈ Finset.range n,
            ((ζ : ℂ) * (rotatedRootsOfUnity (τ n) n j : ℂ)⁻¹) ^ k‖ ^ 2 = (n : ℝ) ^ 2 := by
        have hcomplex : ((∑ j : Fin n,
            ‖∑ k ∈ Finset.range n,
              ((ζ : ℂ) * (rotatedRootsOfUnity (τ n) n j : ℂ)⁻¹) ^ k‖ ^ 2 : ℝ) : ℂ) =
            (n : ℂ) ^ 2 := by
          rw [Complex.ofReal_sum]
          simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
            map_sum, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_comm (s := Finset.univ)]
          have hinner : ∀ k ∈ Finset.range n,
              ∑ x ∈ Finset.range n, ∑ j : Fin n,
                starRingEnd ℂ (((ζ : ℂ) * (rotatedRootsOfUnity (τ n) n j : ℂ)⁻¹) ^ k) *
                  ((ζ : ℂ) * (rotatedRootsOfUnity (τ n) n j : ℂ)⁻¹) ^ x = (n : ℂ) := fun k hk ↦ by
            have hk_lt : k < n := Finset.mem_range.mp hk
            rw [Finset.sum_eq_single k]
            · have hunit : ∀ j : Fin n,
                  starRingEnd ℂ (((ζ : ℂ) * (rotatedRootsOfUnity (τ n) n j : ℂ)⁻¹) ^ k) *
                    ((ζ : ℂ) * (rotatedRootsOfUnity (τ n) n j : ℂ)⁻¹) ^ k = 1 := fun j ↦ by
                let u : ℂ := ((ζ : ℂ) * (rotatedRootsOfUnity (τ n) n j : ℂ)⁻¹) ^ k
                have hu_norm : ‖u‖ = 1 := by simp [u, Circle.norm_coe]
                rw [Complex.conj_mul', ← Complex.ofReal_pow, hu_norm, one_pow, Complex.ofReal_one]
              simp_rw [hunit, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
            · intro x hx hxk
              have hx_lt : x < n := Finset.mem_range.mp hx
              let z0 : ℂ := Complex.exp ((Complex.arg (τ n : ℂ) : ℂ) / (n : ℂ) * Complex.I)
              let ω : ℂ := Complex.exp (2 * Real.pi / (n : ℝ) * Complex.I)
              have hn_ne_c : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
              have hzj_eq : ∀ j : Fin n,
                  (rotatedRootsOfUnity (τ n) n j : ℂ) = z0 * ω ^ (j : ℕ) := fun j ↦ by
                rw [rotatedRootsOfUnity_def, Circle.coe_exp, ← Complex.exp_nat_mul,
                  ← Complex.exp_add]
                congr 1
                push_cast
                field_simp [hn_ne_c]
              have hω_pow_n : ω ^ n = 1 := by
                dsimp only [ω]
                rw [← Complex.exp_nat_mul]
                have harg : (n : ℂ) * (2 * Real.pi / (n : ℝ) * Complex.I) =
                    2 * Real.pi * Complex.I := by
                  push_cast
                  field_simp [hn_ne_c]
                rw [harg, Complex.exp_two_pi_mul_I]
              let r : ℂ := ω ^ ((k : ℤ) - (x : ℤ))
              have hr_pow_n : r ^ n = 1 := by
                dsimp only [r]
                rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hω_pow_n,
                  one_zpow]
              have hr_ne_one : r ≠ 1 := by
                dsimp only [r, ω]
                rw [← Complex.exp_int_mul]
                intro h1
                rw [Complex.exp_eq_one_iff] at h1
                rcases h1 with ⟨m, hm⟩
                have hpi_i : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
                  simp [Real.pi_ne_zero, Complex.I_ne_zero]
                have hm_eq : (((k : ℤ) - (x : ℤ) : ℤ) : ℂ) = (n : ℂ) * (m : ℂ) := by
                  apply mul_left_cancel₀ hpi_i
                  have hm' : (((k : ℤ) - (x : ℤ) : ℤ) : ℂ) *
                      (2 * (Real.pi : ℂ) / (n : ℂ) * Complex.I) =
                      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
                  field_simp [hn_ne_c] at hm' ⊢
                  exact hm'
                have hm_int : (k : ℤ) - (x : ℤ) = (n : ℤ) * m := by exact_mod_cast hm_eq
                have hk_z : (k : ℤ) < (n : ℤ) := by exact_mod_cast hk_lt
                have hx_z : (x : ℤ) < (n : ℤ) := by exact_mod_cast hx_lt
                have hm0 : m = 0 := by nlinarith [k.zero_le, x.zero_le]
                subst hm0
                omega
              let c0 : ℂ := starRingEnd ℂ ((ζ : ℂ) * z0⁻¹) ^ k * ((ζ : ℂ) * z0⁻¹) ^ x
              have hterm_j : ∀ j : Fin n,
                  starRingEnd ℂ (((ζ : ℂ) * (rotatedRootsOfUnity (τ n) n j : ℂ)⁻¹) ^ k) *
                    ((ζ : ℂ) * (rotatedRootsOfUnity (τ n) n j : ℂ)⁻¹) ^ x =
                  c0 * r ^ (j : ℕ) := fun j ↦ by
                have hconj_zj : starRingEnd ℂ (rotatedRootsOfUnity (τ n) n j : ℂ) =
                    (rotatedRootsOfUnity (τ n) n j : ℂ)⁻¹ := by
                  rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
                have hz0_norm : ‖z0‖ = 1 := by
                  dsimp only [z0]
                  rw [show ((Complex.arg (τ n : ℂ) : ℂ) / (n : ℂ) * Complex.I) =
                    ((Complex.arg (τ n : ℂ) / (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                    Complex.norm_exp_ofReal_mul_I]
                have hconj_z0 : starRingEnd ℂ z0 = z0⁻¹ := by
                  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz0_norm]
                  simp
                have hω_norm : ‖ω‖ = 1 := by
                  dsimp only [ω]
                  rw [show (2 * (Real.pi : ℂ) / (n : ℝ) * Complex.I) =
                    ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                    Complex.norm_exp_ofReal_mul_I]
                have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω_norm]; exact one_ne_zero)
                rw [map_pow, map_mul, map_inv₀, hconj_zj, inv_inv, hzj_eq j, mul_inv]
                dsimp only [c0, r]
                rw [map_mul (starRingEnd ℂ) (ζ : ℂ), map_inv₀ (starRingEnd ℂ) z0, hconj_z0,
                  inv_inv, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, ← inv_pow,
                  ← pow_mul, ← pow_mul, ← zpow_natCast ω, ← zpow_natCast (ω⁻¹), inv_zpow,
                  ← zpow_neg, ← zpow_natCast (ω ^ ((k : ℤ) - (x : ℤ))), ← zpow_mul]
                have hexp_eq : ω ^ ((k : ℤ) * (j : ℤ)) * ω ^ (-((x : ℤ) * (j : ℤ))) =
                    ω ^ (((k : ℤ) - (x : ℤ)) * (j : ℤ)) := by
                  rw [← zpow_add₀ hω_ne]
                  congr 1
                  ring
                push_cast
                calc (starRingEnd ℂ (ζ : ℂ) ^ k * (z0 ^ k * ω ^ ((j : ℤ) * (k : ℤ)))) *
                        ((ζ : ℂ) ^ x * ((z0⁻¹) ^ x * ω ^ (-((j : ℤ) * (x : ℤ)))))
                    = (starRingEnd ℂ (ζ : ℂ) ^ k * z0 ^ k) * ((ζ : ℂ) ^ x * (z0⁻¹) ^ x) *
                        (ω ^ ((k : ℤ) * (j : ℤ)) * ω ^ (-((x : ℤ) * (j : ℤ)))) := by
                      rw [mul_comm (j : ℤ) (k : ℤ), mul_comm (j : ℤ) (x : ℤ)]
                      ring
                  _ = (starRingEnd ℂ (ζ : ℂ) ^ k * z0 ^ k) * ((ζ : ℂ) ^ x * (z0⁻¹) ^ x) *
                        ω ^ (((k : ℤ) - (x : ℤ)) * (j : ℤ)) := by rw [hexp_eq]
              simp_rw [hterm_j, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
              have hgeom_r : (∑ j ∈ Finset.range n, r ^ j) * (r - 1) = r ^ n - 1 :=
                geom_sum_mul r n
              rw [hr_pow_n, sub_self] at hgeom_r
              have hsum0 : ∑ j ∈ Finset.range n, r ^ j = 0 :=
                (mul_eq_zero.mp hgeom_r).resolve_right (sub_ne_zero.mpr hr_ne_one)
              rw [hsum0, mul_zero]
            · intro hk_not; exact absurd hk hk_not
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
        exact_mod_cast hcomplex
      have hW_norm_ne : ‖(nodalPoly (rotatedRootsOfUnity (τ n) n)).eval (ζ : ℂ)‖ ≠ 0 := by
        refine norm_ne_zero_iff.mpr ?_
        rw [eval_nodalPoly, Finset.prod_ne_zero_iff]
        intro j _
        exact sub_ne_zero.mpr fun h ↦ hex j (Subtype.ext h)
      have hquad_eq : ∑ j : Fin n, 1 / ‖(ζ : ℂ) - (rotatedRootsOfUnity (τ n) n j : ℂ)‖ ^ 2 =
          (n : ℝ) ^ 2 / ‖(nodalPoly (rotatedRootsOfUnity (τ n) n)).eval (ζ : ℂ)‖ ^ 2 := by
        have hW_ne : ‖(nodalPoly (rotatedRootsOfUnity (τ n) n)).eval (ζ : ℂ)‖ ^ 2 ≠ 0 :=
          pow_ne_zero 2 hW_norm_ne
        apply mul_left_cancel₀ hW_ne
        rw [Finset.mul_sum]
        simp_rw [mul_one_div, hterm_eq, horth, mul_div_cancel₀ _ hW_ne]
      rw [hquad_eq]
      have hn2_ne : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hn_pos.ne'
      have hW_ne : ‖(nodalPoly (rotatedRootsOfUnity (τ n) n)).eval (ζ : ℂ)‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 hW_norm_ne
      field_simp [hn2_ne, hW_ne]
      exact le_rfl

/-- **Remark 1 (i)**: `O(δ^p)` with `p > 1/2` implies `o(δ^{1/2})` as `δ → 0⁺`. -/
theorem isLittleOHalf_of_isBigOPower {ω : ℝ → ℝ} {p : ℝ} (hp : 1 / 2 < p)
    (hω : IsBigOPower ω p) : IsLittleOHalf ω := by
  have hpow : Asymptotics.IsLittleO (nhdsWithin 0 (Set.Ioi 0))
      (fun δ : ℝ ↦ δ ^ p) (fun δ : ℝ ↦ δ ^ ((1 : ℝ) / 2)) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have heq : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
          (δ ^ p) / (δ ^ ((1 : ℝ) / 2)) = δ ^ (p - 1 / 2) := by
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        have hδ_pos : 0 < δ := Set.mem_Ioi.mp hδ
        rw [← Real.rpow_sub hδ_pos]
      have hlim : Tendsto (fun δ : ℝ ↦ δ ^ (p - 1 / 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hcont : ContinuousAt (fun δ : ℝ ↦ δ ^ (p - 1 / 2)) 0 :=
          Real.continuousAt_rpow_const 0 (p - 1 / 2) (Or.inr (sub_pos.mpr hp).le)
        have hlim0 := hcont.tendsto
        rw [Real.zero_rpow (sub_pos.mpr hp).ne'] at hlim0
        exact hlim0.mono_left nhdsWithin_le_nhds
      exact hlim.congr' (heq.mono fun _ h ↦ h.symm)
    · filter_upwards [self_mem_nhdsWithin] with δ hδ h0
      exfalso
      exact (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hδ) _).ne' h0
  exact hω.trans_isLittleO hpow

/-- **Remark 1 (ii)**: uniform convergence of Laurent Lagrange interpolation at rotated `n`-th
roots of unity for any `F : C(Circle, ℂ)` with `λ(F, δ) = o(δ^{1/2})`. -/
theorem remark_1_roots_of_unity_littleO (F : C(Circle, ℂ))
    (hF : IsLittleOHalf (circleModulus F)) (p q : ℕ → ℕ)
    (hpq : ∀ n ≥ 2, p n + q n = n - 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hr_lim : Tendsto (fun n : ℕ ↦ (p n : ℝ) / ((n : ℝ) - 1)) atTop (nhds r))
    (τ : ℕ → Circle) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ ζ : Circle,
      ‖evalCircle (laurentLagrangeInterp (p n) (rotatedRootsOfUnity (τ n) n)
        (fun j ↦ F (rotatedRootsOfUnity (τ n) n j))) ζ - F ζ‖ < ε :=
  theorem_2_laurent_lagrange_convergence F hF p q hpq hr0 hr1 hr_lim
    (fun n ↦ rotatedRootsOfUnity (τ n) n) (isAdmissibleCircleNodes_rotatedRootsOfUnity τ)

/-- **Theorem 1**: uniform convergence of Laurent Lagrange interpolation at the
`n`-th roots of unimodular complex numbers `τ_n` for `F : C(Circle, ℂ)` with
`λ(F, δ) = O(δ^p)` (`p > 1/2`). -/
theorem theorem_1_roots_of_unity_convergence (F : C(Circle, ℂ)) {α : ℝ} (hα : 1 / 2 < α)
    (hF : IsBigOPower (circleModulus F) α) (p q : ℕ → ℕ)
    (hpq : ∀ n ≥ 2, p n + q n = n - 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hr_lim : Tendsto (fun n : ℕ ↦ (p n : ℝ) / ((n : ℝ) - 1)) atTop (nhds r))
    (τ : ℕ → Circle) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ ζ : Circle,
      ‖evalCircle (laurentLagrangeInterp (p n) (rotatedRootsOfUnity (τ n) n)
        (fun j ↦ F (rotatedRootsOfUnity (τ n) n j))) ζ - F ζ‖ < ε :=
  remark_1_roots_of_unity_littleO F (isLittleOHalf_of_isBigOPower hα hF) p q hpq hr0 hr1 hr_lim τ

end Papers.arxiv_1705_06802
