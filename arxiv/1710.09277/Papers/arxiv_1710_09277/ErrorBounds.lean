module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You Gao, Tao Qian, Vladimir Temlyakov,
   Long-fei Cao, "Aspects of 2D-Adaptive Fourier Decompositions", arXiv:1710.09277,
   https://arxiv.org/abs/1710.09277. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Error Bounds for Weak Orthogonal and Pre-Orthogonal Greedy Algorithms

This module formalizes the general complex Hilbert space greedy algorithm definitions and error
bounds from Section II-B/C and Section III of Gao, Qian, Temlyakov, and Cao (`arXiv:1710.09277`):

- Unit-norm dictionaries $\mathcal{D}$ and the $\ell^1$-variation class
  $\mathcal{H}(\mathcal{D}, M)$.
- Prefix subspaces, orthogonal remainders, pre-orthogonal normalized candidates $\xi_j^\psi$,
  and realizations of WGA, WOGA, and WPre-OGA.
- The tangential directional-derivative limit for pre-orthogonal candidates and the completed
  dictionary $\tilde{\mathcal{D}} = \bigcup_{k=0}^\infty \mathcal{D}_k$.
- Temlyakov's quadratic recurrence inequality.
- The *a posteriori* WOGA error bound in terms of projection residuals $v_k$.
- The WPre-OGA error bound in $\mathcal{H}(\mathcal{D}, M)$ in terms of $r_k$, the Pre-OGA
  $O(n^{-1/2})$ bound under subspace-adapted directional derivatives, the variation-infimum
  comparison $N_f \le M_f$, and explicit two-dimensional witnesses.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1710_09277

open scoped InnerProductSpace
open Filter Topology

noncomputable section

/-! ### 1. Dictionaries and the $\ell^1$-Variation Class $\mathcal{H}(\mathcal{D}, M)$ -/

section UnitDictDef

variable {H : Type*} [NormedAddCommGroup H]

/-- A nonempty subset `D` of a complex Hilbert space `H` is a unit dictionary if every element
has unit norm. -/
def IsUnitDictionary (D : Set H) : Prop :=
  D.Nonempty ∧ ∀ ψ ∈ D, ‖ψ‖ = 1

theorem IsUnitDictionary.nonempty {D : Set H} (hD : IsUnitDictionary D) : D.Nonempty :=
  hD.1

theorem IsUnitDictionary.norm_eq_one {D : Set H} (hD : IsUnitDictionary D) {ψ : H}
    (hψ : ψ ∈ D) : ‖ψ‖ = 1 :=
  hD.2 ψ hψ

end UnitDictDef

section VariationClassBasics

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The $\ell^1$-variation class $\mathcal{H}(\mathcal{D}, M)$ of elements `f : H` representable
as unconditionally convergent series $\sum_{k=0}^\infty c_k \psi_k$ with $\psi_k \in \mathcal{D}$
and $\sum_{k=0}^\infty |c_k| \le M$. -/
def variationClass (D : Set H) (M : ℝ) : Set H :=
  {f : H | ∃ (ψ : ℕ → H) (c : ℕ → ℂ),
    (∀ k, ψ k ∈ D) ∧ Summable (fun k ↦ ‖c k‖) ∧
      HasSum (fun k ↦ c k • ψ k) f ∧ ∑' k, ‖c k‖ ≤ M}

theorem mem_variationClass_iff {D : Set H} {M : ℝ} {f : H} :
    f ∈ variationClass D M ↔
      ∃ (ψ : ℕ → H) (c : ℕ → ℂ),
        (∀ k, ψ k ∈ D) ∧ Summable (fun k ↦ ‖c k‖) ∧
          HasSum (fun k ↦ c k • ψ k) f ∧ ∑' k, ‖c k‖ ≤ M :=
  Iff.rfl

/-- Every `f ∈ variationClass D M` satisfies `‖f‖ ≤ M` when `D` is a unit dictionary. -/
theorem norm_le_of_mem_variationClass {D : Set H} (hD : IsUnitDictionary D) {M : ℝ} {f : H}
    (hf : f ∈ variationClass D M) : ‖f‖ ≤ M := by
  rcases hf with ⟨ψ, c, hψD, hc_sum, hf_sum, hc_le⟩
  have hterm : ∀ k, ‖c k • ψ k‖ = ‖c k‖ := fun k ↦ by
    rw [norm_smul, hD.norm_eq_one (hψD k), mul_one]
  have hsum_norm : Summable (fun k ↦ ‖c k • ψ k‖) := by
    simpa only [hterm] using hc_sum
  calc
    ‖f‖ = ‖∑' k, c k • ψ k‖ := by rw [hf_sum.tsum_eq]
    _ ≤ ∑' k, ‖c k • ψ k‖ := norm_tsum_le_tsum_norm hsum_norm
    _ = ∑' k, ‖c k‖ := by simp only [hterm]
    _ ≤ M := hc_le

end VariationClassBasics

section HilbertSetup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For a unit dictionary `D`, the set of magnitudes `‖⟪g, ψ⟫_ℂ‖` over `ψ ∈ D` is bounded
above by `‖g‖`. -/
theorem bddAbove_range_norm_inner_of_isUnitDictionary {D : Set H} (hD : IsUnitDictionary D)
    (g : H) : BddAbove (Set.range fun ψ : D ↦ ‖⟪g, (ψ : H)⟫_ℂ‖) := by
  refine ⟨‖g‖, ?_⟩
  rintro _ ⟨ψ, rfl⟩
  calc
    ‖⟪g, (ψ : H)⟫_ℂ‖ ≤ ‖g‖ * ‖(ψ : H)‖ := norm_inner_le_norm g (ψ : H)
    _ = ‖g‖ * 1 := by rw [hD.norm_eq_one ψ.2]
    _ = ‖g‖ := mul_one ‖g‖

/-- Fundamental variation-class inner-product bound: for `f ∈ variationClass D M` over a unit
dictionary `D` and any `g : H`, `‖⟪g, f⟫_ℂ‖ ≤ M * ⨆ ψ : D, ‖⟪g, (ψ : H)⟫_ℂ‖`. -/
theorem norm_inner_le_mul_iSup_of_mem_variationClass {D : Set H} (hD : IsUnitDictionary D)
    {M : ℝ} {f : H} (hf : f ∈ variationClass D M) (g : H) :
    ‖⟪g, f⟫_ℂ‖ ≤ M * ⨆ ψ : D, ‖⟪g, (ψ : H)⟫_ℂ‖ := by
  rcases hf with ⟨ψ, c, hψD, hc_sum, hf_sum, hc_le⟩
  rcases hD.nonempty with ⟨d₀, hd₀⟩
  have hbdd := bddAbove_range_norm_inner_of_isUnitDictionary hD g
  set S : ℝ := ⨆ d : D, ‖⟪g, (d : H)⟫_ℂ‖
  have hS_nonneg : 0 ≤ S :=
    le_trans (norm_nonneg _) (le_ciSup hbdd ⟨d₀, hd₀⟩)
  have hinner_sum : HasSum (fun k ↦ c k * ⟪g, ψ k⟫_ℂ) ⟪g, f⟫_ℂ := by
    have hmap := hf_sum.mapL (innerSL ℂ g)
    simpa only [innerSL_apply_apply, inner_smul_right] using hmap
  have hterm_le : ∀ k, ‖c k * ⟪g, ψ k⟫_ℂ‖ ≤ ‖c k‖ * S := fun k ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (le_ciSup hbdd ⟨ψ k, hψD k⟩) (norm_nonneg _)
  have hnorm_sum : Summable (fun k ↦ ‖c k * ⟪g, ψ k⟫_ℂ‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hc_sum.mul_right S)
  calc
    ‖⟪g, f⟫_ℂ‖ = ‖∑' k, c k * ⟪g, ψ k⟫_ℂ‖ := by rw [hinner_sum.tsum_eq]
    _ ≤ ∑' k, ‖c k * ⟪g, ψ k⟫_ℂ‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k, ‖c k‖ * S := hnorm_sum.tsum_le_tsum hterm_le (hc_sum.mul_right S)
    _ = (∑' k, ‖c k‖) * S := tsum_mul_right
    _ ≤ M * S := mul_le_mul_of_nonneg_right hc_le hS_nonneg

/-! ### 2. Prefix Subspaces, Orthogonal Remainders, and Greedy Algorithms -/

/-- The subspace spanned by the first `n` selected dictionary atoms `ψ 0, …, ψ (n - 1)`. -/
def prefixSpan (ψ : ℕ → H) (n : ℕ) : Submodule ℂ H :=
  Submodule.span ℂ (ψ '' Finset.range n)

instance instFiniteDimensionalPrefixSpan (ψ : ℕ → H) (n : ℕ) :
    FiniteDimensional ℂ (prefixSpan ψ n) :=
  FiniteDimensional.span_of_finite ℂ (Set.toFinite _)

@[simp]
theorem prefixSpan_zero (ψ : ℕ → H) : prefixSpan ψ 0 = ⊥ := by
  simp [prefixSpan]

theorem prefixSpan_succ (ψ : ℕ → H) (n : ℕ) :
    prefixSpan ψ (n + 1) = prefixSpan ψ n ⊔ ℂ ∙ ψ n := by
  simp only [prefixSpan, Finset.range_add_one, Finset.coe_insert, Set.image_insert_eq,
    Submodule.span_insert, sup_comm]

/-- The `n`-th orthogonal remainder `f - P_{H_n}(f)` along a sequence `ψ : ℕ → H`. -/
def orthoRemainder (ψ : ℕ → H) (f : H) (n : ℕ) : H :=
  f - (prefixSpan ψ n).starProjection f

@[simp]
theorem orthoRemainder_zero (ψ : ℕ → H) (f : H) : orthoRemainder ψ f 0 = f := by
  simp [orthoRemainder]

theorem orthoRemainder_mem_orthogonal (ψ : ℕ → H) (f : H) (n : ℕ) :
    orthoRemainder ψ f n ∈ (prefixSpan ψ n)ᗮ :=
  (prefixSpan ψ n).sub_starProjection_mem_orthogonal f

theorem inner_orthoRemainder_of_mem {ψ : ℕ → H} {f w : H} {n : ℕ}
    (hw : w ∈ prefixSpan ψ n) : ⟪orthoRemainder ψ f n, w⟫_ℂ = 0 :=
  (prefixSpan ψ n).starProjection_inner_eq_zero f w hw

theorem inner_of_mem_orthoRemainder {ψ : ℕ → H} {f w : H} {n : ℕ}
    (hw : w ∈ prefixSpan ψ n) : ⟪w, orthoRemainder ψ f n⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_orthoRemainder_of_mem hw, map_zero]

/-- Orthogonality of `orthoRemainder ψ f n` to `(prefixSpan ψ n).starProjection f` implies
`⟪orthoRemainder ψ f n, f⟫_ℂ = ‖orthoRemainder ψ f n‖ ^ 2`. -/
theorem inner_orthoRemainder_self (ψ : ℕ → H) (f : H) (n : ℕ) :
    ⟪orthoRemainder ψ f n, f⟫_ℂ = (‖orthoRemainder ψ f n‖ ^ 2 : ℂ) := by
  have hf : f = orthoRemainder ψ f n + (prefixSpan ψ n).starProjection f := by
    simp [orthoRemainder]
  calc
    ⟪orthoRemainder ψ f n, f⟫_ℂ
      = ⟪orthoRemainder ψ f n, orthoRemainder ψ f n + (prefixSpan ψ n).starProjection f⟫_ℂ := by
          nth_rw 2 [hf]
    _ = ⟪orthoRemainder ψ f n, orthoRemainder ψ f n⟫_ℂ +
          ⟪orthoRemainder ψ f n, (prefixSpan ψ n).starProjection f⟫_ℂ := inner_add_right _ _ _
    _ = (‖orthoRemainder ψ f n‖ ^ 2 : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K,
            inner_orthoRemainder_of_mem ((prefixSpan ψ n).starProjection_apply_mem f), add_zero]
          rfl

theorem norm_inner_orthoRemainder_self (ψ : ℕ → H) (f : H) (n : ℕ) :
    ‖⟪f, orthoRemainder ψ f n⟫_ℂ‖ = ‖orthoRemainder ψ f n‖ ^ 2 := by
  rw [norm_inner_symm, inner_orthoRemainder_self, norm_pow, Complex.norm_real, norm_norm]

/-- The pre-orthogonalized normalized candidate $\xi_j^\psi$ (or $B_k^\psi$): zero if $\psi \in K$,
and the unit-norm normalization of $\psi - P_K(\psi)$ otherwise. -/
def preOrthogonalCandidate (K : Submodule ℂ H) [K.HasOrthogonalProjection] (ψ : H) : H := by
  classical
  exact if ψ ∈ K then 0 else NormedSpace.normalize (ψ - K.starProjection ψ)

theorem preOrthogonalCandidate_eq_normalize (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (ψ : H) :
    preOrthogonalCandidate K ψ = NormedSpace.normalize (ψ - K.starProjection ψ) := by
  classical
  unfold preOrthogonalCandidate
  by_cases hψ : ψ ∈ K
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hψ h),
      K.starProjection_eq_self_iff.mpr hψ, sub_self, NormedSpace.normalize_zero_eq_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hψ)]

theorem preOrthogonalCandidate_mem_orthogonal (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (ψ : H) :
    preOrthogonalCandidate K ψ ∈ Kᗮ := by
  rw [preOrthogonalCandidate_eq_normalize, NormedSpace.normalize]
  exact Kᗮ.smul_mem _ (K.sub_starProjection_mem_orthogonal ψ)

theorem norm_preOrthogonalCandidate_eq_one {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    {ψ : H} (hψ : ψ ∉ K) :
    ‖preOrthogonalCandidate K ψ‖ = 1 := by
  rw [preOrthogonalCandidate_eq_normalize]
  refine NormedSpace.norm_normalize ?_
  intro hzero
  exact hψ (K.starProjection_eq_self_iff.mp (sub_eq_zero.mp hzero).symm)

theorem norm_preOrthogonalCandidate_le_one (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (ψ : H) :
    ‖preOrthogonalCandidate K ψ‖ ≤ 1 := by
  by_cases hψ : ψ ∈ K
  · rw [preOrthogonalCandidate_eq_normalize, K.starProjection_eq_self_iff.mpr hψ, sub_self,
      NormedSpace.normalize_zero_eq_zero, norm_zero]
    exact zero_le_one
  · exact (norm_preOrthogonalCandidate_eq_one hψ).le

private lemma bddAbove_range_norm_inner_preOrthogonalCandidate (D : Set H)
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (g : H) :
    BddAbove (Set.range fun d : D ↦ ‖⟪preOrthogonalCandidate K (d : H), g⟫_ℂ‖) := by
  refine ⟨‖g‖, ?_⟩
  rintro _ ⟨d, rfl⟩
  calc
    ‖⟪preOrthogonalCandidate K (d : H), g⟫_ℂ‖ ≤
        ‖preOrthogonalCandidate K (d : H)‖ * ‖g‖ := norm_inner_le_norm _ _
    _ ≤ 1 * ‖g‖ :=
        mul_le_mul_of_nonneg_right (norm_preOrthogonalCandidate_le_one K _) (norm_nonneg _)
    _ = ‖g‖ := one_mul _

theorem inner_preOrthogonalCandidate_of_mem_orthogonal {K : Submodule ℂ H}
    [K.HasOrthogonalProjection] (ψ : H) {g : H} (hg : g ∈ Kᗮ) :
    ⟪preOrthogonalCandidate K ψ, g⟫_ℂ =
      (‖ψ - K.starProjection ψ‖⁻¹ : ℂ) * ⟪ψ, g⟫_ℂ := by
  have hproj : ⟪K.starProjection ψ, g⟫_ℂ = 0 := by
    rw [← inner_conj_symm, (K.mem_orthogonal' g).1 hg _ (K.starProjection_apply_mem ψ), map_zero]
  rw [preOrthogonalCandidate_eq_normalize, NormedSpace.normalize,
    ← Complex.coe_smul, inner_smul_left, inner_sub_left, hproj, sub_zero,
    Complex.conj_ofReal, Complex.ofReal_inv]

theorem norm_inner_preOrthogonalCandidate_of_mem_orthogonal {K : Submodule ℂ H}
    [K.HasOrthogonalProjection] (ψ : H) {g : H} (hg : g ∈ Kᗮ) :
    ‖⟪preOrthogonalCandidate K ψ, g⟫_ℂ‖ =
      ‖ψ - K.starProjection ψ‖⁻¹ * ‖⟪ψ, g⟫_ℂ‖ := by
  rw [inner_preOrthogonalCandidate_of_mem_orthogonal ψ hg, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)]

theorem prefixSpan_succ_eq_sup_preOrthogonalCandidate (ψ : ℕ → H) (n : ℕ) :
    prefixSpan ψ (n + 1) =
      prefixSpan ψ n ⊔ ℂ ∙ preOrthogonalCandidate (prefixSpan ψ n) (ψ n) := by
  rw [prefixSpan_succ]
  set K := prefixSpan ψ n
  by_cases hψ : ψ n ∈ K
  · have hcand0 : preOrthogonalCandidate K (ψ n) = 0 := by
      rw [preOrthogonalCandidate_eq_normalize, K.starProjection_eq_self_iff.mpr hψ, sub_self,
        NormedSpace.normalize_zero_eq_zero]
    rw [hcand0, Submodule.span_zero_singleton, sup_bot_eq,
      sup_of_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hψ)]
  · set w := ψ n - K.starProjection (ψ n)
    set e := preOrthogonalCandidate K (ψ n)
    have he_eq : e = NormedSpace.normalize w := preOrthogonalCandidate_eq_normalize K (ψ n)
    apply le_antisymm
    · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
      have hdecomp : ψ n = K.starProjection (ψ n) + ‖w‖ • e := by
        rw [he_eq, NormedSpace.norm_smul_normalize]
        simp [w]
      rw [hdecomp]
      exact Submodule.add_mem_sup (K.starProjection_apply_mem _)
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e))
    · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
      rw [he_eq, NormedSpace.normalize]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
      · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_left (K.starProjection_apply_mem _)

/-- Step identity for orthogonal remainders: subtracting the projection onto the new
pre-orthogonal candidate `preOrthogonalCandidate (prefixSpan ψ n) (ψ n)`. -/
theorem orthoRemainder_succ (ψ : ℕ → H) (f : H) (n : ℕ) :
    orthoRemainder ψ f (n + 1) =
      orthoRemainder ψ f n -
        (ℂ ∙ preOrthogonalCandidate (prefixSpan ψ n) (ψ n)).starProjection
          (orthoRemainder ψ f n) := by
  set K := prefixSpan ψ n
  set e := preOrthogonalCandidate K (ψ n)
  set r := orthoRemainder ψ f n
  set p := K.starProjection f + (ℂ ∙ e).starProjection r
  have hp_mem : p ∈ prefixSpan ψ (n + 1) := by
    rw [prefixSpan_succ_eq_sup_preOrthogonalCandidate]
    exact Submodule.add_mem_sup (K.starProjection_apply_mem f)
      ((ℂ ∙ e).starProjection_apply_mem r)
  have hfp : f - p = r - (ℂ ∙ e).starProjection r := by
    simp only [p, r, orthoRemainder]
    abel
  have hfp_ortho : f - p ∈ (prefixSpan ψ (n + 1))ᗮ := by
    rw [prefixSpan_succ_eq_sup_preOrthogonalCandidate, hfp, Submodule.mem_orthogonal']
    intro w hw
    rcases Submodule.mem_sup.mp hw with ⟨u, huK, v, hvE, rfl⟩
    have hr_u : ⟪r - (ℂ ∙ e).starProjection r, u⟫_ℂ = 0 := by
      rw [inner_sub_left]
      have hru : ⟪r, u⟫_ℂ = 0 := K.starProjection_inner_eq_zero f u huK
      have he_ortho : e ∈ Kᗮ := preOrthogonalCandidate_mem_orthogonal K (ψ n)
      have hspan_le : ℂ ∙ e ≤ Kᗮ := (Submodule.span_singleton_le_iff_mem _ _).mpr he_ortho
      have hproj_mem : (ℂ ∙ e).starProjection r ∈ Kᗮ :=
        hspan_le ((ℂ ∙ e).starProjection_apply_mem r)
      rw [hru, (K.mem_orthogonal' _).1 hproj_mem u huK, sub_self]
    have hr_v : ⟪r - (ℂ ∙ e).starProjection r, v⟫_ℂ = 0 :=
      (ℂ ∙ e).starProjection_inner_eq_zero r v hvE
    rw [inner_add_right, hr_u, hr_v, add_zero]
  have hproj_eq : (prefixSpan ψ (n + 1)).starProjection f = p :=
    Submodule.eq_starProjection_of_mem_orthogonal hp_mem hfp_ortho
  simp only [orthoRemainder, hproj_eq, hfp]

/-- Energy drop identity for orthogonal remainders:
`‖orthoRemainder ψ f (n + 1)‖ ^ 2 = ‖orthoRemainder ψ f n‖ ^ 2 -
  ‖⟪preOrthogonalCandidate (prefixSpan ψ n) (ψ n), orthoRemainder ψ f n⟫_ℂ‖ ^ 2`. -/
theorem norm_sq_orthoRemainder_succ (ψ : ℕ → H) (f : H) (n : ℕ) :
    ‖orthoRemainder ψ f (n + 1)‖ ^ 2 =
      ‖orthoRemainder ψ f n‖ ^ 2 -
        ‖⟪preOrthogonalCandidate (prefixSpan ψ n) (ψ n), orthoRemainder ψ f n⟫_ℂ‖ ^ 2 := by
  set K := prefixSpan ψ n
  set e := preOrthogonalCandidate K (ψ n)
  set r := orthoRemainder ψ f n
  have hpyth := (ℂ ∙ e).norm_sq_eq_add_norm_sq_starProjection r
  rw [(ℂ ∙ e).starProjection_orthogonal_val r, ← orthoRemainder_succ] at hpyth
  have hproj_norm : ‖(ℂ ∙ e).starProjection r‖ ^ 2 = ‖⟪e, r⟫_ℂ‖ ^ 2 := by
    by_cases hψ : ψ n ∈ K
    · have he0 : e = 0 := by
        rw [show e = preOrthogonalCandidate K (ψ n) from rfl,
          preOrthogonalCandidate_eq_normalize, K.starProjection_eq_self_iff.mpr hψ, sub_self,
          NormedSpace.normalize_zero_eq_zero]
      simp [he0]
    · have he1 : ‖e‖ = 1 := norm_preOrthogonalCandidate_eq_one hψ
      rw [Submodule.starProjection_unit_singleton ℂ he1 r, norm_smul, he1, mul_one]
  linarith

/-- A realization `(ψ, rem)` of the Weak Greedy Algorithm (WGA) with weakness sequence `t`
for `f` over dictionary `D`. -/
def IsWGARealization (D : Set H) (t : ℕ → ℝ) (f : H) (ψ : ℕ → H) (rem : ℕ → H) : Prop :=
  rem 0 = f ∧ ∀ n, ψ n ∈ D ∧ rem (n + 1) = rem n - ⟪ψ n, rem n⟫_ℂ • ψ n ∧
    t n * (⨆ d : D, ‖⟪(d : H), rem n⟫_ℂ‖) ≤ ‖⟪ψ n, rem n⟫_ℂ‖

/-- A sequence `ψ : ℕ → H` is a realization of the Weak Orthogonal Greedy Algorithm (WOGA)
with weakness sequence `t` for `f` over dictionary `D`. -/
def IsWOGARealization (D : Set H) (t : ℕ → ℝ) (f : H) (ψ : ℕ → H) : Prop :=
  ∀ n, ψ n ∈ D ∧
    t n * (⨆ d : D, ‖⟪(d : H), orthoRemainder ψ f n⟫_ℂ‖) ≤ ‖⟪ψ n, orthoRemainder ψ f n⟫_ℂ‖

/-- A sequence `ψ : ℕ → H` is a realization of the Weak Pre-Orthogonal Greedy Algorithm
(WPre-OGA) with weakness sequence `t` for `f` over dictionary `D`. -/
def IsWPreOGARealization (D : Set H) (t : ℕ → ℝ) (f : H) (ψ : ℕ → H) : Prop :=
  ∀ n, ψ n ∈ D ∧
    t n * (⨆ d : D, ‖⟪preOrthogonalCandidate (prefixSpan ψ n) (d : H),
      orthoRemainder ψ f n⟫_ℂ‖) ≤
      ‖⟪preOrthogonalCandidate (prefixSpan ψ n) (ψ n), orthoRemainder ψ f n⟫_ℂ‖

/-! ### 3. Directional Derivative Limits and the Complete Dictionary $\tilde{\mathcal{D}}$ -/

private lemma starProjection_real_smul (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (r : ℝ) (x : H) : K.starProjection (r • x) = r • K.starProjection x := by
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul]

/-- Tangential directional-derivative limit: if $\kappa_0 \in K$,
$(s_k)^{-1}(\kappa_k - \kappa_0) \to d$ with $s_k > 0$, and $d \notin K$, then the
pre-orthogonal candidates of $\kappa_k$ converge to the pre-orthogonal candidate of $d$. -/
theorem tendsto_preOrthogonalCandidate_of_tangential_limit
    (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    {κ : ℕ → H} {κ₀ d : H} {s : ℕ → ℝ}
    (hκ₀ : κ₀ ∈ K) (hs : ∀ k, 0 < s k)
    (htend : Tendsto (fun k ↦ (s k)⁻¹ • (κ k - κ₀)) atTop (𝓝 d))
    (hd : d ∉ K) :
    Tendsto (fun k ↦ preOrthogonalCandidate K (κ k)) atTop
      (𝓝 (preOrthogonalCandidate K d)) := by
  have hproj₀ : K.starProjection κ₀ = κ₀ := K.starProjection_eq_self_iff.mpr hκ₀
  have hrew : ∀ k, preOrthogonalCandidate K (κ k) =
      NormedSpace.normalize
        (((s k)⁻¹ • (κ k - κ₀)) - K.starProjection ((s k)⁻¹ • (κ k - κ₀))) := by
    intro k
    rw [preOrthogonalCandidate_eq_normalize,
      ← NormedSpace.normalize_smul_of_pos (inv_pos.mpr (hs k))]
    congr 1
    rw [starProjection_real_smul, map_sub, hproj₀]
    simp only [smul_sub]
    abel
  simp_rw [hrew]
  rw [preOrthogonalCandidate_eq_normalize]
  have hcont_proj : Continuous (fun x : H ↦ x - K.starProjection x) :=
    continuous_id.sub K.starProjection.continuous
  have hlim_sub :
      Tendsto (fun k ↦ ((s k)⁻¹ • (κ k - κ₀)) - K.starProjection ((s k)⁻¹ • (κ k - κ₀)))
        atTop (𝓝 (d - K.starProjection d)) :=
    (hcont_proj.tendsto d).comp htend
  have hne : d - K.starProjection d ≠ 0 := by
    intro hzero
    exact hd (K.starProjection_eq_self_iff.mp (sub_eq_zero.mp hzero).symm)
  have hcont_norm : ContinuousAt NormedSpace.normalize (d - K.starProjection d) := by
    have hdef : NormedSpace.normalize = fun x : H ↦ ‖x‖⁻¹ • x := rfl
    rw [hdef]
    exact (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hne)).smul continuousAt_id
  exact hcont_norm.tendsto.comp hlim_sub

/-- One directional-derivative enlargement step $\mathcal{D}_{j-1} \mapsto \mathcal{D}_j$,
adjoining all unit-norm limits of difference quotients `(s k)⁻¹ • (x k - x₀)` from `S`. -/
def derivStepDictionary (S : Set H) : Set H :=
  S ∪ {w : H | ‖w‖ = 1 ∧ ∃ (x : ℕ → H) (x₀ : H) (s : ℕ → ℝ),
    (∀ k, x k ∈ S) ∧ x₀ ∈ S ∧ (∀ k, 0 < s k) ∧
      Tendsto (fun k ↦ (s k)⁻¹ • (x k - x₀)) atTop (𝓝 w)}

theorem subset_derivStepDictionary (S : Set H) : S ⊆ derivStepDictionary S :=
  Set.subset_union_left

/-- The `n`-th iterated directional-derivative dictionary $\mathcal{D}_n$. -/
def iteratedDerivDictionary (D : Set H) (n : ℕ) : Set H :=
  Nat.iterate derivStepDictionary n D

@[simp]
theorem iteratedDerivDictionary_zero (D : Set H) : iteratedDerivDictionary D 0 = D := by
  unfold iteratedDerivDictionary
  rfl

@[simp]
theorem iteratedDerivDictionary_succ (D : Set H) (n : ℕ) :
    iteratedDerivDictionary D (n + 1) = derivStepDictionary (iteratedDerivDictionary D n) := by
  unfold iteratedDerivDictionary
  exact Function.iterate_succ_apply' derivStepDictionary n D

theorem iteratedDerivDictionary_mono (D : Set H) {m n : ℕ} (hmn : m ≤ n) :
    iteratedDerivDictionary D m ⊆ iteratedDerivDictionary D n := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | @step k _ ih =>
    rw [iteratedDerivDictionary_succ]
    exact ih.trans (subset_derivStepDictionary _)

/-- The complete dictionary $\tilde{\mathcal{D}} = \bigcup_{n=0}^\infty \mathcal{D}_n$. -/
def completeDictionary (D : Set H) : Set H :=
  ⋃ n, iteratedDerivDictionary D n

theorem subset_completeDictionary (D : Set H) : D ⊆ completeDictionary D :=
  Set.subset_iUnion (iteratedDerivDictionary D) 0

/-- The $\ell^1$-variation class $\mathcal{H}(\tilde{\mathcal{D}}, N)$ over the complete
dictionary $\tilde{\mathcal{D}}$. -/
def completeVariationClass (D : Set H) (N : ℝ) : Set H :=
  {f : H | ∃ (B : ℕ → H) (d : ℕ → ℂ),
    (∀ k, B k ∈ ⋃ l ≤ k, iteratedDerivDictionary D l) ∧ Summable (fun k ↦ ‖d k‖) ∧
      HasSum (fun k ↦ d k • B k) f ∧ ∑' k, ‖d k‖ ≤ N}

theorem mem_completeVariationClass_iff {D : Set H} {N : ℝ} {f : H} :
    f ∈ completeVariationClass D N ↔
      ∃ (B : ℕ → H) (d : ℕ → ℂ),
        (∀ k, B k ∈ ⋃ l ≤ k, iteratedDerivDictionary D l) ∧ Summable (fun k ↦ ‖d k‖) ∧
          HasSum (fun k ↦ d k • B k) f ∧ ∑' k, ‖d k‖ ≤ N :=
  Iff.rfl

end HilbertSetup

/-! ### 4. Temlyakov's Quadratic Recurrence Lemma -/

section TemlyakovRecurrence

/-- General 0-indexed form of Temlyakov's recurrence lemma: if $0 \le a_m$, $a_0 \le A$, and
$a_{m+1} \le a_m (1 - t_m^2 a_m / A)$, then $a_n \le A / (1 + \sum_{k < n} t_k^2)$. -/
theorem temlyakov_seq_bound_general {a t : ℕ → ℝ} {A : ℝ} (hA : 0 < A)
    (ha_nonneg : ∀ m, 0 ≤ a m) (ha0 : a 0 ≤ A)
    (hstep : ∀ m, a (m + 1) ≤ a m * (1 - t m ^ 2 * a m / A)) (n : ℕ) :
    a n ≤ A / (1 + ∑ k ∈ Finset.range n, t k ^ 2) := by
  induction n with
  | zero =>
    simpa using ha0
  | succ m ih =>
    set S : ℝ := 1 + ∑ k ∈ Finset.range m, t k ^ 2
    have hS_pos : 0 < S := by
      have hsum : 0 ≤ ∑ k ∈ Finset.range m, t k ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hS_succ : 1 + ∑ k ∈ Finset.range (m + 1), t k ^ 2 = S + t m ^ 2 := by
      rw [Finset.sum_range_succ, ← add_assoc]
    rw [hS_succ]
    have hS_succ_pos : 0 < S + t m ^ 2 := by nlinarith [sq_nonneg (t m)]
    by_cases ha_succ : a (m + 1) ≤ 0
    · exact le_trans ha_succ (div_nonneg hA.le hS_succ_pos.le)
    push Not at ha_succ
    have hprod_pos : 0 < a m * (1 - t m ^ 2 * a m / A) := lt_of_lt_of_le ha_succ (hstep m)
    have ha_m_pos : 0 < a m := by
      rcases lt_or_eq_of_le (ha_nonneg m) with h | h
      · exact h
      · rw [← h, zero_mul] at hprod_pos
        exact absurd hprod_pos (lt_irrefl 0)
    have hfac_pos : 0 < 1 - t m ^ 2 * a m / A :=
      pos_of_mul_pos_right hprod_pos ha_m_pos.le
    set u : ℝ := t m ^ 2 * a m / A
    have hu_nonneg : 0 ≤ u := div_nonneg (mul_nonneg (sq_nonneg _) ha_m_pos.le) hA.le
    have hinv_ge : 1 + u ≤ (1 - u)⁻¹ := by
      rw [le_inv_comm₀ (by linarith) hfac_pos, inv_eq_one_div, le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg u]
    have ha_inv : S / A ≤ (a m)⁻¹ := by
      have h1 := inv_anti₀ ha_m_pos ih
      rwa [inv_div] at h1
    have hstep_inv : (S + t m ^ 2) / A ≤ (a (m + 1))⁻¹ := by
      have h1 : (a m * (1 - u))⁻¹ ≤ (a (m + 1))⁻¹ :=
        inv_anti₀ ha_succ (hstep m)
      rw [mul_inv] at h1
      have h2 : (S + t m ^ 2) / A ≤ (a m)⁻¹ * (1 - u)⁻¹ := by
        calc
          (S + t m ^ 2) / A = S / A + t m ^ 2 / A := add_div S (t m ^ 2) A
          _ ≤ (a m)⁻¹ + t m ^ 2 / A := by linarith
          _ = (a m)⁻¹ * (1 + u) := by
            have ha_ne : a m ≠ 0 := ha_m_pos.ne'
            dsimp [u]
            field_simp [ha_ne, hA.ne']
          _ ≤ (a m)⁻¹ * (1 - u)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_ge (inv_nonneg.mpr ha_m_pos.le)
      exact le_trans h2 h1
    have hfinal := inv_anti₀ (div_pos hS_succ_pos hA) hstep_inv
    rwa [inv_div, inv_inv] at hfinal

/-- Temlyakov's recurrence lemma with initial parameter $t_0 = 1$. -/
theorem temlyakov_seq_bound {a t : ℕ → ℝ} {A : ℝ} (hA : 0 < A)
    (ha_nonneg : ∀ m, 0 ≤ a m) (ha0 : a 0 ≤ A) (ht0 : t 0 = 1)
    (hstep : ∀ m, a (m + 1) ≤ a m * (1 - t m ^ 2 * a m / A)) (m : ℕ) :
    a (m + 1) ≤ A / (2 + ∑ k ∈ Finset.range m, t (k + 1) ^ 2) := by
  have h := temlyakov_seq_bound_general hA ha_nonneg ha0 hstep (m + 1)
  rw [Finset.sum_range_succ', ht0, one_pow] at h
  have hden : 1 + (∑ k ∈ Finset.range m, t (k + 1) ^ 2 + 1) =
      2 + ∑ k ∈ Finset.range m, t (k + 1) ^ 2 := by ring
  rwa [hden] at h

end TemlyakovRecurrence

/-! ### 5. Subsection III-A: WOGA *A Posteriori* Error Bound -/

section ErrorBoundsSection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The projection residual norm $v_n = \|\psi_n - P_{H_n}(\psi_n)\|$ in WOGA. -/
def wogaResidualNorm (ψ : ℕ → H) (n : ℕ) : ℝ :=
  ‖ψ n - (prefixSpan ψ n).starProjection (ψ n)‖

theorem wogaResidualNorm_sq_eq (ψ : ℕ → H) (n : ℕ) :
    wogaResidualNorm ψ n ^ 2 = ‖ψ n‖ ^ 2 - ‖(prefixSpan ψ n).starProjection (ψ n)‖ ^ 2 := by
  have hpyth := (prefixSpan ψ n).norm_sq_eq_add_norm_sq_starProjection (ψ n)
  rw [(prefixSpan ψ n).starProjection_orthogonal_val (ψ n)] at hpyth
  unfold wogaResidualNorm
  linarith

theorem wogaResidualNorm_le_one {ψ : ℕ → H} {n : ℕ} (hψ : ‖ψ n‖ = 1) :
    wogaResidualNorm ψ n ≤ 1 := by
  have hsq := wogaResidualNorm_sq_eq ψ n
  rw [hψ, one_pow] at hsq
  have hnonneg : 0 ≤ wogaResidualNorm ψ n := norm_nonneg _
  nlinarith [sq_nonneg ‖(prefixSpan ψ n).starProjection (ψ n)‖]

/-- *A posteriori* error bound for WOGA: for $f \in \mathcal{H}(\mathcal{D}, M)$ and any
WOGA realization $\psi$ with $t_k \in (0, 1]$,
$$\|f_n\| \le M \left(1 + \sum_{k=0}^{n-1} \left(\frac{t_k}{v_k}\right)^2\right)^{-1/2}.$$ -/
theorem woga_aposteriori_error_bound {D : Set H} (hD : IsUnitDictionary D) {M : ℝ} (hM : 0 < M)
    {f : H} (hf : f ∈ variationClass D M) {t : ℕ → ℝ} (ht : ∀ k, t k ∈ Set.Ioc 0 1)
    {ψ : ℕ → H} (hwoga : IsWOGARealization D t f ψ) (n : ℕ) :
    ‖orthoRemainder ψ f n‖ ≤
      M * (1 + ∑ k ∈ Finset.range n, (t k / wogaResidualNorm ψ k) ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have hA : 0 < M ^ 2 := sq_pos_of_pos hM
  have ha0 : ‖orthoRemainder ψ f 0‖ ^ 2 ≤ M ^ 2 := by
    rw [orthoRemainder_zero]
    have hfM := norm_le_of_mem_variationClass hD hf
    nlinarith [norm_nonneg f]
  have hstep : ∀ m, ‖orthoRemainder ψ f (m + 1)‖ ^ 2 ≤
      ‖orthoRemainder ψ f m‖ ^ 2 *
        (1 - (t m / wogaResidualNorm ψ m) ^ 2 * ‖orthoRemainder ψ f m‖ ^ 2 / M ^ 2) := by
    intro m
    set r := orthoRemainder ψ f m
    set v := wogaResidualNorm ψ m
    set e := preOrthogonalCandidate (prefixSpan ψ m) (ψ m)
    have hr_ortho : r ∈ (prefixSpan ψ m)ᗮ := orthoRemainder_mem_orthogonal ψ f m
    by_cases hv : v = 0
    · have hdiff0 : ψ m - (prefixSpan ψ m).starProjection (ψ m) = 0 :=
        norm_eq_zero.mp hv
      have hψ_mem : ψ m ∈ prefixSpan ψ m :=
        (prefixSpan ψ m).starProjection_eq_self_iff.mp (sub_eq_zero.mp hdiff0).symm
      have hinner0 : ⟪ψ m, r⟫_ℂ = 0 := inner_of_mem_orthoRemainder hψ_mem
      have hsup0 : (⨆ d : D, ‖⟪(d : H), r⟫_ℂ‖) ≤ 0 := by
        have hsel := (hwoga m).2
        rw [hinner0, norm_zero] at hsel
        exact nonpos_of_mul_nonpos_right hsel (ht m).1
      have hr0 : ‖r‖ = 0 := by
        have h1 : ‖r‖ ^ 2 ≤ M * ⨆ d : D, ‖⟪r, (d : H)⟫_ℂ‖ := by
          have hraw := norm_inner_le_mul_iSup_of_mem_variationClass hD hf r
          rw [norm_inner_symm r f, norm_inner_orthoRemainder_self] at hraw
          exact hraw
        have h1' : ‖r‖ ^ 2 ≤ M * ⨆ d : D, ‖⟪(d : H), r⟫_ℂ‖ := by
          simpa only [norm_inner_symm] using h1
        have h2 : ‖r‖ ^ 2 ≤ 0 := le_trans h1' (mul_nonpos_of_nonneg_of_nonpos hM.le hsup0)
        nlinarith [norm_nonneg r]
      rw [norm_sq_orthoRemainder_succ]
      simp only [r] at hr0
      rw [hr0]
      nlinarith [sq_nonneg ‖⟪e, orthoRemainder ψ f m⟫_ℂ‖]
    · have hv_pos : 0 < v := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
      have he_inner : ‖⟪e, r⟫_ℂ‖ = v⁻¹ * ‖⟪ψ m, r⟫_ℂ‖ :=
        norm_inner_preOrthogonalCandidate_of_mem_orthogonal (ψ m) hr_ortho
      have hvar : ‖r‖ ^ 2 / M ≤ ⨆ d : D, ‖⟪(d : H), r⟫_ℂ‖ := by
        rw [div_le_iff₀ hM, mul_comm]
        have hraw := norm_inner_le_mul_iSup_of_mem_variationClass hD hf r
        rw [norm_inner_symm r f, norm_inner_orthoRemainder_self] at hraw
        simpa only [norm_inner_symm] using hraw
      have hsel : (t m / v) * (‖r‖ ^ 2 / M) ≤ ‖⟪e, r⟫_ℂ‖ := by
        rw [he_inner, div_eq_inv_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hv_pos.le)
        exact le_trans (mul_le_mul_of_nonneg_left hvar (ht m).1.le) (hwoga m).2
      have hsq : ((t m / v) * (‖r‖ ^ 2 / M)) ^ 2 ≤ ‖⟪e, r⟫_ℂ‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (div_nonneg (ht m).1.le hv_pos.le)
          (div_nonneg (sq_nonneg _) hM.le)) hsel 2
      rw [norm_sq_orthoRemainder_succ]
      have halg : ‖r‖ ^ 2 - ‖r‖ ^ 2 * (1 - (t m / v) ^ 2 * ‖r‖ ^ 2 / M ^ 2) =
          ((t m / v) * (‖r‖ ^ 2 / M)) ^ 2 := by
        field_simp [hM.ne']
        ring
      linarith
  have hrec := temlyakov_seq_bound_general hA
    (fun m ↦ sq_nonneg ‖orthoRemainder ψ f m‖) ha0 hstep n
  set S : ℝ := 1 + ∑ k ∈ Finset.range n, (t k / wogaResidualNorm ψ k) ^ 2
  have hS_pos : 0 < S := by
    have hsum : 0 ≤ ∑ k ∈ Finset.range n, (t k / wogaResidualNorm ψ k) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hrhs_sq : (M * S ^ (-(1 / 2 : ℝ))) ^ 2 = M ^ 2 / S := by
    rw [mul_pow, ← Real.rpow_natCast (S ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul hS_pos.le, show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num,
      Real.rpow_neg_one, div_eq_mul_inv]
  have hrhs_nonneg : 0 ≤ M * S ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg hM.le (Real.rpow_nonneg hS_pos.le _)
  rw [← hrhs_sq] at hrec
  nlinarith [norm_nonneg (orthoRemainder ψ f n)]

/-- Comparison with the classical WOGA bound: whenever the projection residuals $v_k$ are
nonzero for $k < n$, the *a posteriori* bound improves upon $M / \sqrt{1 + \sum_{k < n} t_k^2}$. -/
theorem woga_aposteriori_le_classical {D : Set H} (hD : IsUnitDictionary D) {M : ℝ} (hM : 0 < M)
    {t : ℕ → ℝ} (ht : ∀ k, t k ∈ Set.Ioc 0 1)
    {ψ : ℕ → H} (hψD : ∀ k, ψ k ∈ D) {n : ℕ}
    (hv : ∀ k ∈ Finset.range n, wogaResidualNorm ψ k ≠ 0) :
    M * (1 + ∑ k ∈ Finset.range n, (t k / wogaResidualNorm ψ k) ^ 2) ^ (-(1 / 2 : ℝ)) ≤
      M / Real.sqrt (1 + ∑ k ∈ Finset.range n, t k ^ 2) := by
  set S₁ : ℝ := 1 + ∑ k ∈ Finset.range n, t k ^ 2
  set S₂ : ℝ := 1 + ∑ k ∈ Finset.range n, (t k / wogaResidualNorm ψ k) ^ 2
  have hS₁_pos : 0 < S₁ := by
    have : 0 ≤ ∑ k ∈ Finset.range n, t k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hS_le : S₁ ≤ S₂ := by
    refine add_le_add_right (Finset.sum_le_sum fun k hk ↦ ?_) 1
    have hvk_pos : 0 < wogaResidualNorm ψ k :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hv k hk))
    have hvk_le : wogaResidualNorm ψ k ≤ 1 :=
      wogaResidualNorm_le_one (hD.norm_eq_one (hψD k))
    have htk_le : t k ≤ t k / wogaResidualNorm ψ k :=
      (le_div_iff₀ hvk_pos).mpr (mul_le_of_le_one_right (ht k).1.le hvk_le)
    exact pow_le_pow_left₀ (ht k).1.le htk_le 2
  rw [Real.sqrt_eq_rpow, div_eq_mul_inv M, ← Real.rpow_neg hS₁_pos.le]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hS₁_pos hS_le (by norm_num)) hM.le

/-- Unconditional classical WOGA error bound
$\|f_n\| \le M / \sqrt{1 + \sum_{k < n} t_k^2}$ (covering even the degenerate case where
$f$ is already reached before step $n$ so some $v_k = 0$). -/
theorem woga_classical_error_bound {D : Set H} (hD : IsUnitDictionary D) {M : ℝ} (hM : 0 < M)
    {f : H} (hf : f ∈ variationClass D M) {t : ℕ → ℝ} (ht : ∀ k, t k ∈ Set.Ioc 0 1)
    {ψ : ℕ → H} (hwoga : IsWOGARealization D t f ψ) (n : ℕ) :
    ‖orthoRemainder ψ f n‖ ≤ M / Real.sqrt (1 + ∑ k ∈ Finset.range n, t k ^ 2) := by
  by_cases hv : ∀ k ∈ Finset.range n, wogaResidualNorm ψ k ≠ 0
  · exact (woga_aposteriori_error_bound hD hM hf ht hwoga n).trans
      (woga_aposteriori_le_classical hD hM ht (fun k ↦ (hwoga k).1) hv)
  · push Not at hv
    rcases hv with ⟨k, hk_mem, hk0⟩
    have hdiff0 : ψ k - (prefixSpan ψ k).starProjection (ψ k) = 0 := norm_eq_zero.mp hk0
    have hψ_mem : ψ k ∈ prefixSpan ψ k :=
      (prefixSpan ψ k).starProjection_eq_self_iff.mp (sub_eq_zero.mp hdiff0).symm
    have hsup0 : (⨆ d : D, ‖⟪(d : H), orthoRemainder ψ f k⟫_ℂ‖) ≤ 0 := by
      have hsel := (hwoga k).2
      rw [inner_of_mem_orthoRemainder hψ_mem, norm_zero] at hsel
      exact nonpos_of_mul_nonpos_right hsel (ht k).1
    have hrk0 : orthoRemainder ψ f k = 0 := by
      have h1 : ‖orthoRemainder ψ f k‖ ^ 2 ≤
          M * ⨆ d : D, ‖⟪orthoRemainder ψ f k, (d : H)⟫_ℂ‖ := by
        have hraw := norm_inner_le_mul_iSup_of_mem_variationClass hD hf (orthoRemainder ψ f k)
        rw [norm_inner_symm (orthoRemainder ψ f k) f, norm_inner_orthoRemainder_self] at hraw
        exact hraw
      have h1' : ‖orthoRemainder ψ f k‖ ^ 2 ≤
          M * ⨆ d : D, ‖⟪(d : H), orthoRemainder ψ f k⟫_ℂ‖ := by
        simpa only [norm_inner_symm] using h1
      have h2 : ‖orthoRemainder ψ f k‖ ^ 2 ≤ 0 :=
        le_trans h1' (mul_nonpos_of_nonneg_of_nonpos hM.le hsup0)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (orthoRemainder ψ f k)])
    have hzero_ge : ∀ m ≥ k, orthoRemainder ψ f m = 0 := by
      intro m hm
      induction hm with
      | refl => exact hrk0
      | @step j _ ih =>
        have hsq := norm_sq_orthoRemainder_succ ψ f j
        rw [ih, norm_zero] at hsq
        have hj0 : ‖orthoRemainder ψ f (j + 1)‖ = 0 := by
          nlinarith [norm_nonneg (orthoRemainder ψ f (j + 1)),
            sq_nonneg ‖⟪preOrthogonalCandidate (prefixSpan ψ j) (ψ j), 0⟫_ℂ‖]
        exact norm_eq_zero.mp hj0
    have hrn0 : orthoRemainder ψ f n = 0 :=
      hzero_ge n (Nat.le_of_lt (Finset.mem_range.mp hk_mem))
    rw [hrn0, norm_zero]
    exact div_nonneg hM.le (Real.sqrt_nonneg _)

/-! ### 6. Subsection III-B: WPre-OGA Error Bounds and Remark 2 -/

/-- The expansion-atom projection modulus
$r_n = \sup_{k \ge 0} \|\tilde{\psi}_k - P_{H_n}(\tilde{\psi}_k)\|$ for WPre-OGA. -/
def wpreogaModulus (ψ ψ_tilde : ℕ → H) (n : ℕ) : ℝ :=
  ⨆ k, ‖ψ_tilde k - (prefixSpan ψ n).starProjection (ψ_tilde k)‖

private lemma bddAbove_range_wpreogaModulus {D : Set H} (hD : IsUnitDictionary D)
    {ψ_tilde : ℕ → H} (hψ_tilde : ∀ k, ψ_tilde k ∈ D) (ψ : ℕ → H) (n : ℕ) :
    BddAbove (Set.range fun k ↦
      ‖ψ_tilde k - (prefixSpan ψ n).starProjection (ψ_tilde k)‖) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hpyth := (prefixSpan ψ n).norm_sq_eq_add_norm_sq_starProjection (ψ_tilde k)
  rw [(prefixSpan ψ n).starProjection_orthogonal_val (ψ_tilde k),
    hD.norm_eq_one (hψ_tilde k), one_pow] at hpyth
  nlinarith [norm_nonneg (ψ_tilde k - (prefixSpan ψ n).starProjection (ψ_tilde k)),
    sq_nonneg ‖(prefixSpan ψ n).starProjection (ψ_tilde k)‖]

theorem wpreogaModulus_nonneg {D : Set H} (hD : IsUnitDictionary D)
    {ψ_tilde : ℕ → H} (hψ_tilde : ∀ k, ψ_tilde k ∈ D) (ψ : ℕ → H) (n : ℕ) :
    0 ≤ wpreogaModulus ψ ψ_tilde n :=
  le_trans (norm_nonneg _) (le_ciSup (bddAbove_range_wpreogaModulus hD hψ_tilde ψ n) 0)

theorem wpreogaModulus_le_one {D : Set H} (hD : IsUnitDictionary D)
    {ψ_tilde : ℕ → H} (hψ_tilde : ∀ k, ψ_tilde k ∈ D) (ψ : ℕ → H) (n : ℕ) :
    wpreogaModulus ψ ψ_tilde n ≤ 1 := by
  refine ciSup_le fun k ↦ ?_
  have hpyth := (prefixSpan ψ n).norm_sq_eq_add_norm_sq_starProjection (ψ_tilde k)
  rw [(prefixSpan ψ n).starProjection_orthogonal_val (ψ_tilde k),
    hD.norm_eq_one (hψ_tilde k), one_pow] at hpyth
  nlinarith [norm_nonneg (ψ_tilde k - (prefixSpan ψ n).starProjection (ψ_tilde k)),
    sq_nonneg ‖(prefixSpan ψ n).starProjection (ψ_tilde k)‖]

/-- WPre-OGA error bound in $\mathcal{H}(\mathcal{D}, M)$: for $f = \sum_k c_k \tilde{\psi}_k$
with $\sum_k |c_k| \le M$,
$$\|f_n\| \le M \left(1 + \sum_{k=0}^{n-1} \left(\frac{t_k}{r_k}\right)^2\right)^{-1/2}.$$ -/
theorem wpreoga_error_bound_variationClass {D : Set H} (hD : IsUnitDictionary D)
    {M : ℝ} (hM : 0 < M) {f : H} {ψ_tilde : ℕ → H} {c : ℕ → ℂ}
    (hψ_tilde : ∀ k, ψ_tilde k ∈ D) (hc_sum : Summable (fun k ↦ ‖c k‖))
    (hf_sum : HasSum (fun k ↦ c k • ψ_tilde k) f) (hc_le : ∑' k, ‖c k‖ ≤ M)
    {t : ℕ → ℝ} (ht : ∀ k, t k ∈ Set.Ioc 0 1)
    {ψ : ℕ → H} (hwpre : IsWPreOGARealization D t f ψ) (n : ℕ) :
    ‖orthoRemainder ψ f n‖ ≤
      M * (1 + ∑ k ∈ Finset.range n, (t k / wpreogaModulus ψ ψ_tilde k) ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rcases hD.nonempty with ⟨d₀, hd₀⟩
  have hf : f ∈ variationClass D M := ⟨ψ_tilde, c, hψ_tilde, hc_sum, hf_sum, hc_le⟩
  have hA : 0 < M ^ 2 := sq_pos_of_pos hM
  have ha0 : ‖orthoRemainder ψ f 0‖ ^ 2 ≤ M ^ 2 := by
    rw [orthoRemainder_zero]
    have hfM := norm_le_of_mem_variationClass hD hf
    nlinarith [norm_nonneg f]
  have hstep : ∀ m, ‖orthoRemainder ψ f (m + 1)‖ ^ 2 ≤
      ‖orthoRemainder ψ f m‖ ^ 2 *
        (1 - (t m / wpreogaModulus ψ ψ_tilde m) ^ 2 * ‖orthoRemainder ψ f m‖ ^ 2 / M ^ 2) := by
    intro m
    set K := prefixSpan ψ m
    set g := orthoRemainder ψ f m
    set r_m := wpreogaModulus ψ ψ_tilde m
    set S_cand : ℝ := ⨆ d : D, ‖⟪preOrthogonalCandidate K (d : H), g⟫_ℂ‖
    have hg_ortho : g ∈ Kᗮ := orthoRemainder_mem_orthogonal ψ f m
    have hbdd_cand := bddAbove_range_norm_inner_preOrthogonalCandidate D K g
    have hS_cand_nonneg : 0 ≤ S_cand :=
      le_trans (norm_nonneg _) (le_ciSup hbdd_cand ⟨d₀, hd₀⟩)
    have hbdd_mod := bddAbove_range_wpreogaModulus hD hψ_tilde ψ m
    have hterm_inner : ∀ k, ‖⟪g, ψ_tilde k⟫_ℂ‖ ≤ r_m * S_cand := by
      intro k
      rw [norm_inner_symm]
      have h1 : ‖⟪ψ_tilde k, g⟫_ℂ‖ =
          ‖ψ_tilde k - K.starProjection (ψ_tilde k)‖ *
            ‖⟪preOrthogonalCandidate K (ψ_tilde k), g⟫_ℂ‖ := by
        rw [norm_inner_preOrthogonalCandidate_of_mem_orthogonal (ψ_tilde k) hg_ortho,
          ← mul_assoc]
        by_cases hzero : ‖ψ_tilde k - K.starProjection (ψ_tilde k)‖ = 0
        · rw [hzero, zero_mul]
          have hmem : ψ_tilde k ∈ K :=
            K.starProjection_eq_self_iff.mp (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
          rw [inner_of_mem_orthoRemainder hmem, norm_zero, zero_mul]
        · rw [mul_inv_cancel₀ hzero, one_mul]
      rw [h1]
      exact mul_le_mul (le_ciSup hbdd_mod k)
        (le_ciSup hbdd_cand ⟨ψ_tilde k, hψ_tilde k⟩) (norm_nonneg _)
        (wpreogaModulus_nonneg hD hψ_tilde ψ m)
    have hinner_sum : HasSum (fun k ↦ c k * ⟪g, ψ_tilde k⟫_ℂ) ⟪g, f⟫_ℂ := by
      have hmap := hf_sum.mapL (innerSL ℂ g)
      simpa only [innerSL_apply_apply, inner_smul_right] using hmap
    have hterm_series : ∀ k, ‖c k * ⟪g, ψ_tilde k⟫_ℂ‖ ≤ ‖c k‖ * (r_m * S_cand) := fun k ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hterm_inner k) (norm_nonneg _)
    have hnorm_sum : Summable (fun k ↦ ‖c k * ⟪g, ψ_tilde k⟫_ℂ‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_series
        (hc_sum.mul_right (r_m * S_cand))
    have hgf_le : ‖g‖ ^ 2 ≤ M * (r_m * S_cand) := by
      calc
        ‖g‖ ^ 2 = ‖⟪g, f⟫_ℂ‖ := by
          rw [norm_inner_symm g f, norm_inner_orthoRemainder_self]
        _ = ‖∑' k, c k * ⟪g, ψ_tilde k⟫_ℂ‖ := by rw [hinner_sum.tsum_eq]
        _ ≤ ∑' k, ‖c k * ⟪g, ψ_tilde k⟫_ℂ‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' k, ‖c k‖ * (r_m * S_cand) :=
            hnorm_sum.tsum_le_tsum hterm_series (hc_sum.mul_right _)
        _ = (∑' k, ‖c k‖) * (r_m * S_cand) := tsum_mul_right
        _ ≤ M * (r_m * S_cand) :=
            mul_le_mul_of_nonneg_right hc_le
              (mul_nonneg (wpreogaModulus_nonneg hD hψ_tilde ψ m) hS_cand_nonneg)
    by_cases hrm : r_m = 0
    · have hg0 : ‖g‖ = 0 := by
        rw [hrm, zero_mul, mul_zero] at hgf_le
        nlinarith [norm_nonneg g]
      rw [norm_sq_orthoRemainder_succ]
      simp only [g] at hg0
      rw [hg0]
      nlinarith [sq_nonneg ‖⟪preOrthogonalCandidate K (ψ m), orthoRemainder ψ f m⟫_ℂ‖]
    · have hrm_pos : 0 < r_m :=
        lt_of_le_of_ne (wpreogaModulus_nonneg hD hψ_tilde ψ m) (Ne.symm hrm)
      have hS_lower : ‖g‖ ^ 2 / (M * r_m) ≤ S_cand := by
        rw [div_le_iff₀ (mul_pos hM hrm_pos)]
        linarith
      have hsel : (t m / r_m) * (‖g‖ ^ 2 / M) ≤
          ‖⟪preOrthogonalCandidate K (ψ m), g⟫_ℂ‖ := by
        have hrew : (t m / r_m) * (‖g‖ ^ 2 / M) = t m * (‖g‖ ^ 2 / (M * r_m)) := by
          field_simp [hM.ne', hrm_pos.ne']
        rw [hrew]
        exact le_trans (mul_le_mul_of_nonneg_left hS_lower (ht m).1.le) (hwpre m).2
      have hsq : ((t m / r_m) * (‖g‖ ^ 2 / M)) ^ 2 ≤
          ‖⟪preOrthogonalCandidate K (ψ m), g⟫_ℂ‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (div_nonneg (ht m).1.le hrm_pos.le)
          (div_nonneg (sq_nonneg _) hM.le)) hsel 2
      rw [norm_sq_orthoRemainder_succ]
      have halg : ‖g‖ ^ 2 - ‖g‖ ^ 2 * (1 - (t m / r_m) ^ 2 * ‖g‖ ^ 2 / M ^ 2) =
          ((t m / r_m) * (‖g‖ ^ 2 / M)) ^ 2 := by
        field_simp [hM.ne']
        ring
      linarith
  have hrec := temlyakov_seq_bound_general hA
    (fun m ↦ sq_nonneg ‖orthoRemainder ψ f m‖) ha0 hstep n
  set S : ℝ := 1 + ∑ k ∈ Finset.range n, (t k / wpreogaModulus ψ ψ_tilde k) ^ 2
  have hS_pos : 0 < S := by
    have hsum : 0 ≤ ∑ k ∈ Finset.range n, (t k / wpreogaModulus ψ ψ_tilde k) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hrhs_sq : (M * S ^ (-(1 / 2 : ℝ))) ^ 2 = M ^ 2 / S := by
    rw [mul_pow, ← Real.rpow_natCast (S ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul hS_pos.le, show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num,
      Real.rpow_neg_one, div_eq_mul_inv]
  have hrhs_nonneg : 0 ≤ M * S ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg hM.le (Real.rpow_nonneg hS_pos.le _)
  rw [← hrhs_sq] at hrec
  nlinarith [norm_nonneg (orthoRemainder ψ f n)]

/-- Subspace-adapted directional-derivative enlargement step relative to a subspace `K`:
adjoins unit-norm limits of difference quotients `(s k)⁻¹ • (x k - x₀)` taken at base points
`x₀ ∈ S ∩ K` (matching the tangential derivative mechanism at repeated parameters). -/
def subspaceAdaptedDerivStep (K : Submodule ℂ H) (S : Set H) : Set H :=
  S ∪ {w : H | ‖w‖ = 1 ∧ ∃ (x : ℕ → H) (x₀ : H) (s : ℕ → ℝ),
    (∀ k, x k ∈ S) ∧ x₀ ∈ S ∧ x₀ ∈ K ∧ (∀ k, 0 < s k) ∧
      Tendsto (fun k ↦ (s k)⁻¹ • (x k - x₀)) atTop (𝓝 w)}

/-- The subspace-adapted complete dictionary generated from `D` relative to `K`. -/
def subspaceAdaptedCompleteDict (K : Submodule ℂ H) (D : Set H) : Set H :=
  ⋃ m, Nat.iterate (subspaceAdaptedDerivStep K) m D

theorem subset_subspaceAdaptedCompleteDict (K : Submodule ℂ H) (D : Set H) :
    D ⊆ subspaceAdaptedCompleteDict K D :=
  Set.subset_iUnion (fun m ↦ Nat.iterate (subspaceAdaptedDerivStep K) m D) 0

theorem subspaceAdaptedCompleteDict_mono {K₁ K₂ : Submodule ℂ H} (hK : K₁ ≤ K₂) (D : Set H) :
    subspaceAdaptedCompleteDict K₁ D ⊆ subspaceAdaptedCompleteDict K₂ D := by
  refine Set.iUnion_mono fun m ↦ ?_
  induction m with
  | zero => exact Set.Subset.rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rintro w (hw | ⟨hw1, x, x₀, s, hx, hx₀S, hx₀K, hs, htend⟩)
    · exact Or.inl (ih hw)
    · exact Or.inr ⟨hw1, x, x₀, s, fun k ↦ ih (hx k), ih hx₀S, hK hx₀K, hs, htend⟩

/-- Sharp projection dominance for subspace-adapted directional derivatives: for every
`B ∈ subspaceAdaptedCompleteDict K D` and `g ∈ Kᗮ`,
`‖⟪B, g⟫_ℂ‖ ≤ ⨆ d : D, ‖⟪preOrthogonalCandidate K (d : H), g⟫_ℂ‖`. -/
theorem inner_le_iSup_preOrthogonalCandidate_of_mem_subspaceAdaptedCompleteDict
    {D : Set H} (hD : IsUnitDictionary D) (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    {B : H} (hB : B ∈ subspaceAdaptedCompleteDict K D) {g : H} (hg : g ∈ Kᗮ) :
    ‖⟪B, g⟫_ℂ‖ ≤ ⨆ d : D, ‖⟪preOrthogonalCandidate K (d : H), g⟫_ℂ‖ := by
  rcases hD.nonempty with ⟨d₀, hd₀⟩
  set M_sup : ℝ := ⨆ d : D, ‖⟪preOrthogonalCandidate K (d : H), g⟫_ℂ‖
  have hbdd := bddAbove_range_norm_inner_preOrthogonalCandidate D K g
  have hM_nonneg : 0 ≤ M_sup :=
    le_trans (norm_nonneg _) (le_ciSup hbdd ⟨d₀, hd₀⟩)
  have hind : ∀ m, ∀ y ∈ Nat.iterate (subspaceAdaptedDerivStep K) m D,
      ‖⟪y, g⟫_ℂ‖ ≤ ‖y - K.starProjection y‖ * M_sup := by
    intro m
    induction m with
    | zero =>
      intro y hy
      by_cases hyK : y ∈ K
      · rw [K.starProjection_eq_self_iff.mpr hyK, sub_self, norm_zero, zero_mul]
        have h0 : ⟪y, g⟫_ℂ = 0 := by
          rw [← inner_conj_symm, (K.mem_orthogonal' g).1 hg y hyK, map_zero]
        rw [h0, norm_zero]
      · have hne : ‖y - K.starProjection y‖ ≠ 0 := by
          intro hzero
          exact hyK (K.starProjection_eq_self_iff.mp (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm)
        have hcand := norm_inner_preOrthogonalCandidate_of_mem_orthogonal y hg
        have hle : ‖⟪preOrthogonalCandidate K y, g⟫_ℂ‖ ≤ M_sup :=
          le_ciSup hbdd ⟨y, hy⟩
        rw [hcand] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (norm_nonneg (y - K.starProjection y))
        rwa [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hmul
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rintro y (hy | ⟨_, x, x₀, s, hx, _, hx₀K, hs, htend⟩)
      · exact ih y hy
      · have hx₀_inner : ⟪x₀, g⟫_ℂ = 0 := by
          rw [← inner_conj_symm, (K.mem_orthogonal' g).1 hg x₀ hx₀K, map_zero]
        have hx₀_proj : K.starProjection x₀ = x₀ := K.starProjection_eq_self_iff.mpr hx₀K
        have hstep_le : ∀ k,
            ‖⟪(s k)⁻¹ • (x k - x₀), g⟫_ℂ‖ ≤
              ‖((s k)⁻¹ • (x k - x₀)) - K.starProjection ((s k)⁻¹ • (x k - x₀))‖ * M_sup := by
          intro k
          have hs_inv_pos : 0 < (s k)⁻¹ := inv_pos.mpr (hs k)
          have hlin : ⟪(s k)⁻¹ • (x k - x₀), g⟫_ℂ = (((s k)⁻¹ : ℝ) : ℂ) * ⟪x k, g⟫_ℂ := by
            rw [← Complex.coe_smul, inner_smul_left, inner_sub_left, hx₀_inner, sub_zero,
              Complex.conj_ofReal]
          have hproj_rew :
              ((s k)⁻¹ • (x k - x₀)) - K.starProjection ((s k)⁻¹ • (x k - x₀)) =
                (s k)⁻¹ • (x k - K.starProjection (x k)) := by
            rw [starProjection_real_smul, map_sub, hx₀_proj, ← smul_sub,
              sub_sub_sub_cancel_right]
          rw [hlin, hproj_rew, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hs_inv_pos.le, norm_smul,
            Real.norm_of_nonneg hs_inv_pos.le, mul_assoc]
          exact mul_le_mul_of_nonneg_left (ih (x k) (hx k)) hs_inv_pos.le
        have hcont_lhs : Continuous (fun z : H ↦ ‖⟪z, g⟫_ℂ‖) :=
          (continuous_id.inner continuous_const).norm
        have hcont_rhs : Continuous (fun z : H ↦ ‖z - K.starProjection z‖ * M_sup) :=
          (continuous_norm.comp (continuous_id.sub K.starProjection.continuous)).mul
            continuous_const
        exact le_of_tendsto_of_tendsto (hcont_lhs.continuousAt.tendsto.comp htend)
          (hcont_rhs.continuousAt.tendsto.comp htend) (Eventually.of_forall hstep_le)
  rcases Set.mem_iUnion.mp hB with ⟨m, hm⟩
  have hB_bound := hind m B hm
  have hB_norm : ‖B‖ = 1 := by
    induction m with
    | zero => exact hD.norm_eq_one hm
    | succ m ih =>
      rw [Function.iterate_succ_apply'] at hm
      rcases hm with hm | ⟨hw1, _⟩
      · exact ih hm
      · exact hw1
  have hpyth := K.norm_sq_eq_add_norm_sq_starProjection B
  rw [K.starProjection_orthogonal_val B, hB_norm, one_pow] at hpyth
  have hB_sub_le : ‖B - K.starProjection B‖ ≤ 1 := by
    nlinarith [norm_nonneg (B - K.starProjection B), sq_nonneg ‖K.starProjection B‖]
  calc
    ‖⟪B, g⟫_ℂ‖ ≤ ‖B - K.starProjection B‖ * M_sup := hB_bound
    _ ≤ 1 * M_sup := mul_le_mul_of_nonneg_right hB_sub_le hM_nonneg
    _ = M_sup := one_mul M_sup

private theorem preoga_bound_of_step_representations {D : Set H} (hD : IsUnitDictionary D)
    {N : ℝ} (hN : 0 < N) {f : H} (hfN : ‖f‖ ≤ N) {ψ : ℕ → H}
    (hwpre : IsWPreOGARealization D (fun _ ↦ 1) f ψ) (n : ℕ)
    (hstep_rep : ∀ m < n, ∃ (B : ℕ → H) (d : ℕ → ℂ),
      (∀ j, ‖⟪B j, orthoRemainder ψ f m⟫_ℂ‖ ≤
        ⨆ a : D, ‖⟪preOrthogonalCandidate (prefixSpan ψ m) (a : H),
          orthoRemainder ψ f m⟫_ℂ‖) ∧
        Summable (fun j ↦ ‖d j‖) ∧ HasSum (fun j ↦ d j • B j) f ∧ ∑' j, ‖d j‖ ≤ N) :
    ‖orthoRemainder ψ f n‖ ≤ N / Real.sqrt ((n : ℝ) + 1) := by
  rcases hD.nonempty with ⟨d₀, hd₀⟩
  set t_trunc : ℕ → ℝ := fun k ↦ if k < n then 1 else 0
  have hA : 0 < N ^ 2 := sq_pos_of_pos hN
  have ha0 : ‖orthoRemainder ψ f 0‖ ^ 2 ≤ N ^ 2 := by
    rw [orthoRemainder_zero]
    nlinarith [norm_nonneg f]
  have hstep : ∀ m, ‖orthoRemainder ψ f (m + 1)‖ ^ 2 ≤
      ‖orthoRemainder ψ f m‖ ^ 2 *
        (1 - t_trunc m ^ 2 * ‖orthoRemainder ψ f m‖ ^ 2 / N ^ 2) := by
    intro m
    by_cases hm : m < n
    · simp only [t_trunc, hm, ↓reduceIte, one_pow, one_mul]
      rcases hstep_rep m hm with ⟨B, d, hB_dom, hd_sum, hf_sum, hd_le⟩
      set K := prefixSpan ψ m
      set g := orthoRemainder ψ f m
      set S_cand : ℝ := ⨆ a : D, ‖⟪preOrthogonalCandidate K (a : H), g⟫_ℂ‖
      have hbdd := bddAbove_range_norm_inner_preOrthogonalCandidate D K g
      have hS_nonneg : 0 ≤ S_cand :=
        le_trans (norm_nonneg _) (le_ciSup hbdd ⟨d₀, hd₀⟩)
      have hinner_sum : HasSum (fun j ↦ d j * ⟪g, B j⟫_ℂ) ⟪g, f⟫_ℂ := by
        have hmap := hf_sum.mapL (innerSL ℂ g)
        simpa only [innerSL_apply_apply, inner_smul_right] using hmap
      have hterm_le : ∀ j, ‖d j * ⟪g, B j⟫_ℂ‖ ≤ ‖d j‖ * S_cand := fun j ↦ by
        rw [norm_mul, norm_inner_symm]
        exact mul_le_mul_of_nonneg_left (hB_dom j) (norm_nonneg _)
      have hnorm_sum : Summable (fun j ↦ ‖d j * ⟪g, B j⟫_ℂ‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hd_sum.mul_right S_cand)
      have hgf_le : ‖g‖ ^ 2 ≤ N * S_cand := by
        calc
          ‖g‖ ^ 2 = ‖⟪g, f⟫_ℂ‖ := by
            rw [norm_inner_symm g f, norm_inner_orthoRemainder_self]
          _ = ‖∑' j, d j * ⟪g, B j⟫_ℂ‖ := by rw [hinner_sum.tsum_eq]
          _ ≤ ∑' j, ‖d j * ⟪g, B j⟫_ℂ‖ := norm_tsum_le_tsum_norm hnorm_sum
          _ ≤ ∑' j, ‖d j‖ * S_cand :=
              hnorm_sum.tsum_le_tsum hterm_le (hd_sum.mul_right S_cand)
          _ = (∑' j, ‖d j‖) * S_cand := tsum_mul_right
          _ ≤ N * S_cand := mul_le_mul_of_nonneg_right hd_le hS_nonneg
      have hsel := (hwpre m).2
      simp only [one_mul] at hsel
      have hlower : ‖g‖ ^ 2 / N ≤ ‖⟪preOrthogonalCandidate K (ψ m), g⟫_ℂ‖ :=
        le_trans ((div_le_iff₀ hN).mpr (by linarith)) hsel
      have hsq : (‖g‖ ^ 2 / N) ^ 2 ≤ ‖⟪preOrthogonalCandidate K (ψ m), g⟫_ℂ‖ ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (sq_nonneg _) hN.le) hlower 2
      rw [norm_sq_orthoRemainder_succ]
      have halg : ‖g‖ ^ 2 - ‖g‖ ^ 2 * (1 - ‖g‖ ^ 2 / N ^ 2) = (‖g‖ ^ 2 / N) ^ 2 := by
        field_simp [hN.ne']
        ring
      linarith
    · simp only [t_trunc, hm, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul, zero_div, sub_zero, mul_one]
      rw [norm_sq_orthoRemainder_succ]
      nlinarith [sq_nonneg ‖⟪preOrthogonalCandidate (prefixSpan ψ m) (ψ m),
        orthoRemainder ψ f m⟫_ℂ‖]
  have hrec := temlyakov_seq_bound_general hA
    (fun m ↦ sq_nonneg ‖orthoRemainder ψ f m‖) ha0 hstep n
  have hsum_t : ∑ k ∈ Finset.range n, t_trunc k ^ 2 = (n : ℝ) := by
    have hcongr : ∑ k ∈ Finset.range n, t_trunc k ^ 2 = ∑ _ ∈ Finset.range n, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [t_trunc, Finset.mem_range.mp hk]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hsum_t, add_comm] at hrec
  have hdenom_pos : 0 < (n : ℝ) + 1 := by positivity
  have hrhs_sq : (N / Real.sqrt ((n : ℝ) + 1)) ^ 2 = N ^ 2 / ((n : ℝ) + 1) := by
    rw [div_pow, Real.sq_sqrt hdenom_pos.le]
  rw [← hrhs_sq] at hrec
  nlinarith [norm_nonneg (orthoRemainder ψ f n),
    div_nonneg hN.le (Real.sqrt_nonneg ((n : ℝ) + 1))]

/-- Sharp Pre-OGA error bound (`\label{poganeb}`, eq. (46)) for $f \in \mathcal{H}(\mathcal{D}, N)$
admitting subspace-adapted directional-derivative representations at each step $m < n$:
`‖orthoRemainder ψ f n‖ ≤ N / Real.sqrt ((n : ℝ) + 1)`. -/
theorem preoga_error_bound_subspaceAdapted {D : Set H} (hD : IsUnitDictionary D)
    {N : ℝ} (hN : 0 < N) {f : H} (hf : f ∈ variationClass D N) {ψ : ℕ → H}
    (hwpre : IsWPreOGARealization D (fun _ ↦ 1) f ψ) (n : ℕ)
    (hf_step : ∀ m < n, ∃ (B : ℕ → H) (d : ℕ → ℂ),
      (∀ j, B j ∈ subspaceAdaptedCompleteDict (prefixSpan ψ m) D) ∧
        Summable (fun j ↦ ‖d j‖) ∧ HasSum (fun j ↦ d j • B j) f ∧ ∑' j, ‖d j‖ ≤ N) :
    ‖orthoRemainder ψ f n‖ ≤ N / Real.sqrt ((n : ℝ) + 1) := by
  refine preoga_bound_of_step_representations hD hN (norm_le_of_mem_variationClass hD hf)
    hwpre n fun m hm ↦ ?_
  rcases hf_step m hm with ⟨B, d, hBD, hd_sum, hf_sum, hd_le⟩
  exact ⟨B, d, fun j ↦
    inner_le_iSup_preOrthogonalCandidate_of_mem_subspaceAdaptedCompleteDict
      hD (prefixSpan ψ m) (hBD j) (orthoRemainder_mem_orthogonal ψ f m),
    hd_sum, hf_sum, hd_le⟩

/-- Pre-OGA error bound (`\label{poganeb}`, eq. (46)) for
$f \in \mathcal{H}(\tilde{\mathcal{D}}, N)$ assuming the step-wise projection dominance
inequality (eq. (44)): `‖orthoRemainder ψ f n‖ ≤ N / Real.sqrt ((n : ℝ) + 1)`. -/
theorem preoga_error_bound_completeVariationClass {D : Set H} (hD : IsUnitDictionary D)
    {N : ℝ} (hN : 0 < N) {f : H} (hf : f ∈ completeVariationClass D N)
    {ψ : ℕ → H} (hwpre : IsWPreOGARealization D (fun _ ↦ 1) f ψ) (n : ℕ)
    (hdom : ∀ k < n, ∀ B ∈ completeDictionary D,
      ‖⟪B, orthoRemainder ψ f k⟫_ℂ‖ ≤
        ⨆ d : D, ‖⟪preOrthogonalCandidate (prefixSpan ψ k) (d : H),
          orthoRemainder ψ f k⟫_ℂ‖) :
    ‖orthoRemainder ψ f n‖ ≤ N / Real.sqrt ((n : ℝ) + 1) := by
  rcases hf with ⟨B, d, hBD, hd_sum, hf_sum, hd_le⟩
  have hB_complete : ∀ j, B j ∈ completeDictionary D := by
    intro j
    rcases Set.mem_iUnion.mp (hBD j) with ⟨l, hl⟩
    rcases Set.mem_iUnion.mp hl with ⟨_, hBl⟩
    exact Set.mem_iUnion.mpr ⟨l, hBl⟩
  have hB_unit : ∀ j, ‖B j‖ = 1 := by
    intro j
    rcases Set.mem_iUnion.mp (hB_complete j) with ⟨l, hBl⟩
    induction l generalizing j with
    | zero => exact hD.norm_eq_one hBl
    | succ l ih =>
      rw [iteratedDerivDictionary_succ] at hBl
      rcases hBl with hBl | ⟨hw1, _⟩
      · exact ih j hBl
      · exact hw1
  have hterm : ∀ j, ‖d j • B j‖ = ‖d j‖ := fun j ↦ by
    rw [norm_smul, hB_unit j, mul_one]
  have hsum_norm : Summable (fun j ↦ ‖d j • B j‖) := by
    simpa only [hterm] using hd_sum
  have hfN : ‖f‖ ≤ N := by
    calc
      ‖f‖ = ‖∑' j, d j • B j‖ := by rw [hf_sum.tsum_eq]
      _ ≤ ∑' j, ‖d j • B j‖ := norm_tsum_le_tsum_norm hsum_norm
      _ = ∑' j, ‖d j‖ := by simp only [hterm]
      _ ≤ N := hd_le
  exact preoga_bound_of_step_representations hD hN hfN hwpre n fun m hm ↦
    ⟨B, d, fun j ↦ hdom m hm (B j) (hB_complete j), hd_sum, hf_sum, hd_le⟩

/-- Remark 2 (inclusion):
$\mathcal{H}(\mathcal{D}, M) \subseteq \mathcal{H}(\tilde{\mathcal{D}}, M)$. -/
theorem variationClass_subset_completeVariationClass (D : Set H) (M : ℝ) :
    variationClass D M ⊆ completeVariationClass D M := by
  rintro f ⟨ψ, c, hψD, hc_sum, hf_sum, hc_le⟩
  refine ⟨ψ, c, fun k ↦ ?_, hc_sum, hf_sum, hc_le⟩
  exact Set.mem_iUnion₂.mpr ⟨0, Nat.zero_le k, hψD k⟩

/-- Remark 2 (infimum inequality): $N_f \le M_f$, where
$N_f = \inf \{N : f \in \mathcal{H}(\tilde{\mathcal{D}}, N)\}$ and
$M_f = \inf \{M : f \in \mathcal{H}(\mathcal{D}, M)\}$. -/
theorem completeVariationInf_le_variationInf (D : Set H) (f : H)
    (hf : ∃ M, f ∈ variationClass D M) :
    sInf {N : ℝ | f ∈ completeVariationClass D N} ≤ sInf {M : ℝ | f ∈ variationClass D M} := by
  refine csInf_le_csInf ?_ hf fun M hM ↦ variationClass_subset_completeVariationClass D M hM
  refine ⟨0, ?_⟩
  rintro N ⟨_, d, _, _, _, hd_le⟩
  exact le_trans (tsum_nonneg fun _ ↦ norm_nonneg _) hd_le

private lemma starProjection_congr {K₁ K₂ : Submodule ℂ H} [K₁.HasOrthogonalProjection]
    [K₂.HasOrthogonalProjection] (h : K₁ = K₂) (x : H) :
    K₁.starProjection x = K₂.starProjection x := by
  subst h
  rfl

end ErrorBoundsSection

/-! ### 7. Concrete Two-Dimensional Witnesses and Sharp Counterexample -/

section ConcreteWitnesses

private lemma euclidean2_inner (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪x, y⟫_ℂ = star (x 0) * y 0 + star (x 1) * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma preOrthogonalCandidate_prefixSpan_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ψ : ℕ → H) (x : H) :
    preOrthogonalCandidate (prefixSpan ψ 0) x = NormedSpace.normalize x := by
  rw [preOrthogonalCandidate_eq_normalize, starProjection_congr (prefixSpan_zero ψ) x,
    Submodule.starProjection_bot, zero_apply, sub_zero]

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: there exist a unit dictionary `D`,
a function `f ∈ variationClass D 1`, and an exact greedy sequence `ψ` (`t k = 1`) that
simultaneously realizes WOGA and WPre-OGA with exact convergence in one step. -/
theorem exists_woga_and_wpreoga_witness_euclidean2 :
    ∃ (D : Set (EuclideanSpace ℂ (Fin 2))) (f : EuclideanSpace ℂ (Fin 2))
      (ψ : ℕ → EuclideanSpace ℂ (Fin 2)),
      IsUnitDictionary D ∧
      f ∈ variationClass D 1 ∧
      IsWOGARealization D (fun _ ↦ 1) f ψ ∧
      IsWPreOGARealization D (fun _ ↦ 1) f ψ ∧
      ‖orthoRemainder ψ f 1‖ = 0 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := !₂[(1 : ℂ), 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := !₂[(0 : ℂ), 1]
  let D : Set (EuclideanSpace ℂ (Fin 2)) := {e₀, e₁}
  let ψ : ℕ → EuclideanSpace ℂ (Fin 2) := fun k ↦ if k = 0 then e₁ else e₀
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀, Fin.sum_univ_two]
  have he₁_norm : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₁, Fin.sum_univ_two]
  have hD : IsUnitDictionary D := by
    refine ⟨⟨e₀, Or.inl rfl⟩, ?_⟩
    rintro x (rfl | rfl)
    · exact he₀_norm
    · exact he₁_norm
  have hf : e₁ ∈ variationClass D 1 := by
    let coeffs : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
    have hsum_v : HasSum (fun k ↦ coeffs k • e₁) e₁ := by
      have h0 : HasSum (fun k : ℕ ↦ (if k = 0 then (1 : ℂ) else 0) • e₁)
          ((if (0 : ℕ) = 0 then (1 : ℂ) else 0) • e₁) :=
        hasSum_single 0 fun k hk ↦ by simp only [hk, ↓reduceIte, zero_smul]
      simpa only [coeffs, ↓reduceIte, one_smul] using h0
    have hsum_c : HasSum (fun k ↦ ‖coeffs k‖) 1 := by
      have h0 : HasSum (fun k : ℕ ↦ ‖if k = 0 then (1 : ℂ) else 0‖)
          ‖if (0 : ℕ) = 0 then (1 : ℂ) else 0‖ :=
        hasSum_single 0 fun k hk ↦ by simp only [hk, ↓reduceIte, norm_zero]
      simpa only [coeffs, ↓reduceIte, norm_one] using h0
    refine ⟨fun _ ↦ e₁, coeffs, fun _ ↦ Or.inr rfl, hsum_c.summable, hsum_v, ?_⟩
    rw [hsum_c.tsum_eq]
  have hinner_e₀_e₁ : ⟪e₀, e₁⟫_ℂ = 0 := by rw [euclidean2_inner]; simp [e₀, e₁]
  have hspan1 : prefixSpan ψ 1 = ℂ ∙ e₁ := by simp [prefixSpan, ψ]
  have hrem1 : orthoRemainder ψ e₁ 1 = 0 := by
    simp [orthoRemainder, (prefixSpan ψ 1).starProjection_eq_self_iff.mpr
      (hspan1 ▸ Submodule.mem_span_singleton_self e₁)]
  have hrem_pos : ∀ n ≥ 1, orthoRemainder ψ e₁ n = 0 := by
    intro n hn
    induction hn with
    | refl => exact hrem1
    | @step m _ ih =>
      have hsq := norm_sq_orthoRemainder_succ ψ e₁ m
      rw [ih, norm_zero] at hsq
      have hm0 : ‖orthoRemainder ψ e₁ (m + 1)‖ = 0 := by
        nlinarith [norm_nonneg (orthoRemainder ψ e₁ (m + 1)),
          sq_nonneg ‖⟪preOrthogonalCandidate (prefixSpan ψ m) (ψ m), 0⟫_ℂ‖]
      exact norm_eq_zero.mp hm0
  have hwoga : IsWOGARealization D (fun _ ↦ 1) e₁ ψ := by
    intro n
    refine ⟨by by_cases hn : n = 0 <;> simp [ψ, D, hn], ?_⟩
    simp only [one_mul]
    rcases n with _ | m
    · rw [orthoRemainder_zero]
      have hψ0 : ‖⟪ψ 0, e₁⟫_ℂ‖ = 1 := by
        rw [show ⟪ψ 0, e₁⟫_ℂ = 1 by rw [euclidean2_inner]; simp [ψ, e₁], norm_one]
      rw [hψ0]
      refine ciSup_le ?_
      rintro ⟨x, rfl | rfl⟩
      · rw [hinner_e₀_e₁, norm_zero]; exact zero_le_one
      · rw [show ⟪e₁, e₁⟫_ℂ = 1 by rw [euclidean2_inner]; simp [e₁], norm_one]
    · rw [hrem_pos (m + 1) (by omega), inner_zero_right, norm_zero]
      exact ciSup_le fun _ ↦ by simp
  have hwpre : IsWPreOGARealization D (fun _ ↦ 1) e₁ ψ := by
    intro n
    refine ⟨by by_cases hn : n = 0 <;> simp [ψ, D, hn], ?_⟩
    simp only [one_mul]
    rcases n with _ | m
    · rw [orthoRemainder_zero]
      have hψ0 : ‖⟪preOrthogonalCandidate (prefixSpan ψ 0) (ψ 0), e₁⟫_ℂ‖ = 1 := by
        rw [preOrthogonalCandidate_prefixSpan_zero,
          NormedSpace.normalize_eq_self_of_norm_eq_one (by simp [ψ, he₁_norm]),
          show ⟪ψ 0, e₁⟫_ℂ = 1 by rw [euclidean2_inner]; simp [ψ, e₁], norm_one]
      rw [hψ0]
      refine ciSup_le ?_
      rintro ⟨x, rfl | rfl⟩
      · rw [preOrthogonalCandidate_prefixSpan_zero,
          NormedSpace.normalize_eq_self_of_norm_eq_one he₀_norm, hinner_e₀_e₁, norm_zero]
        exact zero_le_one
      · rw [preOrthogonalCandidate_prefixSpan_zero,
          NormedSpace.normalize_eq_self_of_norm_eq_one he₁_norm,
          show ⟪e₁, e₁⟫_ℂ = 1 by rw [euclidean2_inner]; simp [e₁], norm_one]
    · rw [hrem_pos (m + 1) (by omega), inner_zero_right, norm_zero]
      exact ciSup_le fun _ ↦ by simp
  exact ⟨D, e₁, ψ, hD, hf, hwoga, hwpre, by rw [hrem1, norm_zero]⟩

/-- Counterexample showing why the subspace-adapted base-point condition in
`preoga_error_bound_subspaceAdapted` is essential: on `EuclideanSpace ℂ (Fin 2)` with the
rational unit-circle arc dictionary `D = {((1 - t^2)/(1 + t^2), 2t/(1 + t^2)) : t ∈ [-1/3, 1/3]}`
(spanning `ℂ^2`), `f = (0, 1)` lies in `completeVariationClass D 1`, admits an exact Pre-OGA
realization (`t k = 1`), yet satisfies `‖orthoRemainder ψ f 1‖ = 4 / 5 > 1 / √2`. -/
theorem counterexample_completeVariationClass_bound :
    ∃ (D : Set (EuclideanSpace ℂ (Fin 2))) (f : EuclideanSpace ℂ (Fin 2))
      (ψ : ℕ → EuclideanSpace ℂ (Fin 2)),
      IsUnitDictionary D ∧
      Submodule.span ℂ D = ⊤ ∧
      f ∈ completeVariationClass D 1 ∧
      IsWPreOGARealization D (fun _ ↦ 1) f ψ ∧
      1 / Real.sqrt ((1 : ℝ) + 1) < ‖orthoRemainder ψ f 1‖ := by
  let arc : ℝ → EuclideanSpace ℂ (Fin 2) := fun u ↦
    !₂[(((1 - u ^ 2) / (1 + u ^ 2) : ℝ) : ℂ), (((2 * u) / (1 + u ^ 2) : ℝ) : ℂ)]
  let D : Set (EuclideanSpace ℂ (Fin 2)) :=
    {v | ∃ u ∈ Set.Icc (-(1 / 3 : ℝ)) (1 / 3), v = arc u}
  let f : EuclideanSpace ℂ (Fin 2) := !₂[(0 : ℂ), 1]
  let ψ : ℕ → EuclideanSpace ℂ (Fin 2) := fun k ↦ if k = 0 then arc (1 / 3) else arc 0
  have harc_norm : ∀ u : ℝ, ‖arc u‖ = 1 := by
    intro u
    have hden : (0 : ℝ) < 1 + u ^ 2 := by positivity
    rw [EuclideanSpace.norm_eq]
    simp only [arc, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [show ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 + (2 * u / (1 + u ^ 2)) ^ 2 = 1 by
      field_simp [hden.ne']; ring, Real.sqrt_one]
  have hD : IsUnitDictionary D := by
    refine ⟨⟨arc 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩
    rintro _ ⟨u, _, rfl⟩; exact harc_norm u
  have harc_zero : arc 0 = !₂[(1 : ℂ), 0] := by ext i; fin_cases i <;> simp [arc]
  have harc_third : arc (1 / 3) = !₂[(4 / 5 : ℂ), 3 / 5] := by
    ext i; fin_cases i <;> simp [arc] <;> norm_num
  have hspan_pair : ∀ x : EuclideanSpace ℂ (Fin 2),
      x ∈ Submodule.span ℂ ({arc 0, arc (1 / 3)} : Set (EuclideanSpace ℂ (Fin 2))) := by
    intro x
    have h0_mem : arc 0 ∈ Submodule.span ℂ ({arc 0, arc (1 / 3)} : Set _) :=
      Submodule.subset_span (Set.mem_insert _ _)
    have h1_mem : arc (1 / 3) ∈ Submodule.span ℂ ({arc 0, arc (1 / 3)} : Set _) :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hx : x = (x 0 - (4 / 3 : ℂ) * x 1) • arc 0 + ((5 / 3 : ℂ) * x 1) • arc (1 / 3) := by
      rw [harc_zero, harc_third]
      ext i; fin_cases i <;> simp <;> ring
    rw [hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0_mem) (Submodule.smul_mem _ _ h1_mem)
  have hspan : Submodule.span ℂ D = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hsub : ({arc 0, arc (1 / 3)} : Set (EuclideanSpace ℂ (Fin 2))) ⊆ D := by
      rintro v (rfl | rfl)
      · exact ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
      · exact ⟨1 / 3, ⟨by norm_num, by norm_num⟩, rfl⟩
    exact Submodule.span_mono hsub (hspan_pair x)
  have hf_mem_D1 : f ∈ iteratedDerivDictionary D 1 := by
    refine Or.inr ⟨?_, fun k ↦ arc (1 / ((k : ℝ) + 3)), arc 0, fun k ↦ 2 / ((k : ℝ) + 3),
      ?_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩, fun k ↦ by positivity, ?_⟩
    · rw [EuclideanSpace.norm_eq]; simp [f, Fin.sum_univ_two]
    · intro k
      refine ⟨1 / ((k : ℝ) + 3), ⟨by linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 3) by positivity],
        ?_⟩, rfl⟩
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    · set w : ℕ → EuclideanSpace ℂ (Fin 2) := fun k ↦
        !₂[((-(1 / ((k : ℝ) + 3)) / (1 + (1 / ((k : ℝ) + 3)) ^ 2) : ℝ) : ℂ),
          ((1 / (1 + (1 / ((k : ℝ) + 3)) ^ 2) : ℝ) : ℂ)]
      have hrew : ∀ k : ℕ, (2 / ((k : ℝ) + 3))⁻¹ • (arc (1 / ((k : ℝ) + 3)) - arc 0) = w k := by
        intro k
        have hk_pos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
        have hden_pos : (0 : ℝ) < 1 + (1 / ((k : ℝ) + 3)) ^ 2 := by positivity
        ext i; fin_cases i
        · have h0 : (((2 / ((k : ℝ) + 3))⁻¹ : ℝ) : ℂ) *
              (((1 - (1 / ((k : ℝ) + 3)) ^ 2) / (1 + (1 / ((k : ℝ) + 3)) ^ 2) : ℝ) - 1) =
              (((-(1 / ((k : ℝ) + 3)) / (1 + (1 / ((k : ℝ) + 3)) ^ 2) : ℝ)) : ℂ) := by
            norm_cast; field_simp [hk_pos.ne', hden_pos.ne']; ring
          simpa [w, arc, Complex.real_smul] using h0
        · have h1 : (((2 / ((k : ℝ) + 3))⁻¹ : ℝ) : ℂ) *
              (((2 * (1 / ((k : ℝ) + 3))) / (1 + (1 / ((k : ℝ) + 3)) ^ 2) : ℝ) - 0) =
              (((1 / (1 + (1 / ((k : ℝ) + 3)) ^ 2) : ℝ)) : ℂ) := by
            norm_cast; field_simp [hk_pos.ne', hden_pos.ne']; ring
          simpa [w, arc, Complex.real_smul] using h1
      simp_rw [hrew]; rw [tendsto_iff_norm_sub_tendsto_zero]
      have h1_div : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 3)) atTop (𝓝 0) := by
        refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp
          (tendsto_add_atTop_nat 2)).congr fun k ↦ ?_
        dsimp [Function.comp]; push_cast; ring_nf
      have hden : Tendsto (fun k : ℕ ↦ 1 + (1 / ((k : ℝ) + 3)) ^ 2) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (h1_div.pow 2)
      have ha_lim : Tendsto
          (fun k : ℕ ↦ -(1 / ((k : ℝ) + 3)) / (1 + (1 / ((k : ℝ) + 3)) ^ 2))
          atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (h1_div.neg).mul (hden.inv₀ one_ne_zero)
      have hb_lim : Tendsto
          (fun k : ℕ ↦ 1 / (1 + (1 / ((k : ℝ) + 3)) ^ 2) - 1) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ 1 / (1 + (1 / ((k : ℝ) + 3)) ^ 2)) atTop (𝓝 1) := by
          simpa [one_div] using hden.inv₀ one_ne_zero
        simpa using h1.sub (tendsto_const_nhds (x := (1 : ℝ)))
      have hnorm_rew : ∀ k : ℕ, ‖w k - f‖ =
          Real.sqrt ((-(1 / ((k : ℝ) + 3)) / (1 + (1 / ((k : ℝ) + 3)) ^ 2)) ^ 2 +
            (1 / (1 + (1 / ((k : ℝ) + 3)) ^ 2) - 1) ^ 2) := by
        intro k; rw [EuclideanSpace.norm_eq]
        simp only [w, f, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, ← Complex.ofReal_one,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [hnorm_rew]
      have hsum_lim : Tendsto
          (fun k : ℕ ↦ (-(1 / ((k : ℝ) + 3)) / (1 + (1 / ((k : ℝ) + 3)) ^ 2)) ^ 2 +
            (1 / (1 + (1 / ((k : ℝ) + 3)) ^ 2) - 1) ^ 2) atTop (𝓝 0) := by
        simpa using (ha_lim.pow 2).add (hb_lim.pow 2)
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsum_lim
  have hf_complete : f ∈ completeVariationClass D 1 := by
    let atoms : ℕ → EuclideanSpace ℂ (Fin 2) := fun k ↦ if k = 0 then arc 0 else f
    let coeffs : ℕ → ℂ := fun k ↦ if k = 1 then 1 else 0
    have hsum_v : HasSum (fun k ↦ coeffs k • atoms k) f := by
      have h1 : HasSum
          (fun k : ℕ ↦ (if k = 1 then (1 : ℂ) else 0) • (if k = 0 then arc 0 else f))
          ((if (1 : ℕ) = 1 then (1 : ℂ) else 0) • (if (1 : ℕ) = 0 then arc 0 else f)) :=
        hasSum_single 1 fun k hk ↦ by simp only [hk, ↓reduceIte, zero_smul]
      simpa only [coeffs, atoms, ↓reduceIte, one_ne_zero, one_smul] using h1
    have hsum_c : HasSum (fun k ↦ ‖coeffs k‖) 1 := by
      have h1 : HasSum (fun k : ℕ ↦ ‖if k = 1 then (1 : ℂ) else 0‖)
          ‖if (1 : ℕ) = 1 then (1 : ℂ) else 0‖ :=
        hasSum_single 1 fun k hk ↦ by simp only [hk, ↓reduceIte, norm_zero]
      simpa only [coeffs, ↓reduceIte, norm_one] using h1
    refine ⟨atoms, coeffs, ?_, hsum_c.summable, hsum_v, ?_⟩
    · intro k; rcases k with _ | k
      · exact Set.mem_iUnion₂.mpr ⟨0, le_rfl, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
      · exact Set.mem_iUnion₂.mpr ⟨1, Nat.succ_le_succ (Nat.zero_le k), hf_mem_D1⟩
    · rw [hsum_c.tsum_eq]
  have hspan1 : prefixSpan ψ 1 = ℂ ∙ arc (1 / 3) := by simp [prefixSpan, ψ]
  have hrem1 : orthoRemainder ψ f 1 = !₂[-(12 / 25 : ℂ), 16 / 25] := by
    have hproj1 : (prefixSpan ψ 1).starProjection f = (3 / 5 : ℂ) • arc (1 / 3) := by
      rw [starProjection_congr hspan1 f,
        Submodule.starProjection_unit_singleton ℂ (harc_norm (1 / 3)) f]
      have hinner : ⟪arc (1 / 3), f⟫_ℂ = 3 / 5 := by
        rw [harc_third, euclidean2_inner]; simp [f]
      rw [hinner]
    simp only [orthoRemainder, hproj1, harc_third]
    ext i; fin_cases i <;> simp [f] <;> norm_num
  have hnorm1 : ‖orthoRemainder ψ f 1‖ = 4 / 5 := by
    rw [hrem1, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_neg, Complex.norm_div, Complex.norm_ofNat]
    rw [show ((12 : ℝ) / 25) ^ 2 + (16 / 25) ^ 2 = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hwpre : IsWPreOGARealization D (fun _ ↦ 1) f ψ := by
    have : Nonempty D := hD.nonempty.to_subtype
    intro n
    refine ⟨?_, ?_⟩
    · by_cases hn : n = 0
      · simp only [ψ, hn, ↓reduceIte]; exact ⟨1 / 3, ⟨by norm_num, by norm_num⟩, rfl⟩
      · simp only [ψ, hn, ↓reduceIte]; exact ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
    simp only [one_mul]
    rcases n with _ | _ | m
    · rw [orthoRemainder_zero]
      have hψ0 : ‖⟪preOrthogonalCandidate (prefixSpan ψ 0) (ψ 0), f⟫_ℂ‖ = 3 / 5 := by
        rw [preOrthogonalCandidate_prefixSpan_zero,
          NormedSpace.normalize_eq_self_of_norm_eq_one (by simpa [ψ] using harc_norm (1 / 3))]
        have hval : ⟪ψ 0, f⟫_ℂ = 3 / 5 := by
          change ⟪arc (1 / 3), f⟫_ℂ = 3 / 5
          rw [harc_third, euclidean2_inner]; simp [f]
        rw [hval]; norm_num
      rw [hψ0]
      refine ciSup_le ?_
      rintro ⟨x, u, hu, rfl⟩
      rw [preOrthogonalCandidate_prefixSpan_zero,
        NormedSpace.normalize_eq_self_of_norm_eq_one (harc_norm u)]
      have hinner_u : ‖⟪arc u, f⟫_ℂ‖ = |2 * u / (1 + u ^ 2)| := by
        have hval : ⟪arc u, f⟫_ℂ = (((2 * u) / (1 + u ^ 2) : ℝ) : ℂ) := by
          rw [euclidean2_inner]; simp [arc, f]
        rw [hval, Complex.norm_real, Real.norm_eq_abs]
      rw [hinner_u]
      have hden : (0 : ℝ) < 1 + u ^ 2 := by positivity
      rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
      have hu_abs : |u| ≤ 1 / 3 := abs_le.mpr hu
      have habs_mul : |2 * u| = 2 * |u| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg u, sq_abs u]
    · have hproj_arc0 : (prefixSpan ψ 1).starProjection (arc 0) = (4 / 5 : ℂ) • arc (1 / 3) := by
        rw [starProjection_congr hspan1 (arc 0),
          Submodule.starProjection_unit_singleton ℂ (harc_norm (1 / 3)) (arc 0)]
        have hinner0 : ⟪arc (1 / 3), arc 0⟫_ℂ = 4 / 5 := by
          rw [harc_third, harc_zero, euclidean2_inner]; simp
        rw [hinner0]
      have hdiff_arc0 : arc 0 - (prefixSpan ψ 1).starProjection (arc 0) =
          (3 / 5 : ℝ) • !₂[(3 / 5 : ℂ), -(4 / 5 : ℂ)] := by
        rw [hproj_arc0, harc_zero, harc_third]
        ext i; fin_cases i <;> simp [Complex.real_smul] <;> norm_num
      have hunit_norm : ‖(!₂[(3 / 5 : ℂ), -(4 / 5 : ℂ)] : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, norm_neg, Complex.norm_div, Complex.norm_ofNat]
        rw [show ((3 : ℝ) / 5) ^ 2 + (4 / 5) ^ 2 = 1 ^ 2 by norm_num, Real.sqrt_sq zero_le_one]
      have hcand1 : preOrthogonalCandidate (prefixSpan ψ 1) (ψ 1) =
          !₂[(3 / 5 : ℂ), -(4 / 5 : ℂ)] := by
        change preOrthogonalCandidate (prefixSpan ψ 1) (arc 0) = _
        rw [preOrthogonalCandidate_eq_normalize, hdiff_arc0,
          NormedSpace.normalize_smul_of_pos (by norm_num : (0 : ℝ) < 3 / 5),
          NormedSpace.normalize_eq_self_of_norm_eq_one hunit_norm]
      have hrhs1 : ‖⟪preOrthogonalCandidate (prefixSpan ψ 1) (ψ 1), orthoRemainder ψ f 1⟫_ℂ‖ =
          4 / 5 := by
        rw [hcand1, hrem1, euclidean2_inner]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          star_div₀, star_ofNat, star_neg]
        have hval : (3 / 5 : ℂ) * -(12 / 25) + -(4 / 5 : ℂ) * (16 / 25) = (-4 / 5 : ℝ) := by
          push_cast; norm_num
        rw [hval, Complex.norm_real, Real.norm_eq_abs]; norm_num
      rw [hrhs1]
      refine ciSup_le fun d ↦ (norm_inner_le_norm _ _).trans ?_
      rw [hnorm1]
      exact mul_le_of_le_one_left (by norm_num) (norm_preOrthogonalCandidate_le_one _ _)
    · have hspan_top : prefixSpan ψ (m + 2) = ⊤ := by
        rw [eq_top_iff]; intro x _
        have hsub : ({arc 0, arc (1 / 3)} : Set (EuclideanSpace ℂ (Fin 2))) ⊆
            ψ '' Finset.range (m + 2) := by
          rintro v (rfl | rfl)
          · exact ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
          · exact ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
        exact Submodule.span_mono hsub (hspan_pair x)
      have hrem_zero : orthoRemainder ψ f (m + 2) = 0 := by
        have hproj : (prefixSpan ψ (m + 2)).starProjection f = f :=
          (prefixSpan ψ (m + 2)).starProjection_eq_self_iff.mpr
            (hspan_top.symm ▸ Submodule.mem_top)
        simp [orthoRemainder, hproj]
      rw [hrem_zero, inner_zero_right, norm_zero]
      exact ciSup_le fun _ ↦ by simp
  refine ⟨D, f, ψ, hD, hspan, hf_complete, hwpre, ?_⟩
  rw [hnorm1, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num)),
    ← sq_lt_sq₀ zero_le_one (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

end ConcreteWitnesses

end

end Papers.arxiv_1710_09277
