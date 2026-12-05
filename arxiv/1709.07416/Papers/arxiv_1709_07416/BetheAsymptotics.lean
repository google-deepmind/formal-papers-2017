module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ammar Husain, "Completeness of the Six
   Vertex Model with Reflecting Boundary Conditions", arXiv:1709.07416 (v1),
   https://arxiv.org/abs/1709.07416v1. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_1709_07416.RMatrixAndReflection

/-!
# Asymptotic Structure of Solutions to the Boundary Bethe Equations

Formalizes the exact reflecting-boundary Bethe ansatz equations (`exactSiteFactor`,
`exactBetheLHS`, `exactBetheEquation`, `IsExactBetheRoot`), the asymptotic sector
$0 < \mathrm{Re}(t_1) < \cdots < \mathrm{Re}(t_N)$, hyperbolic ratio limits as
$\mathrm{Re}(t_N) \to +\infty$, and Proposition 3.1 (decoupling for zero, single, and
multiple diverging rapidities, the quadratic equation for $w_M^2$, and generic non-singularity)
from Section 3 of `arXiv:1709.07416v1`.

## Main declarations

- `Papers.arxiv_1709_07416.exactSiteFactor`,
  `Papers.arxiv_1709_07416.exactBetheLHS`,
  `Papers.arxiv_1709_07416.exactBetheEquation`,
  `Papers.arxiv_1709_07416.IsExactBetheRoot`: The exact reflecting-boundary Bethe ansatz
  equations on rapidities $v_1, \dots, v_M$ with inhomogeneities $t_1, \dots, t_N$ and boundary
  parameters $\xi_+, \xi_-$.
- `Papers.arxiv_1709_07416.InAsymptoticSector`: Ordered chamber
  $0 < \mathrm{Re}(t_1) < \cdots < \mathrm{Re}(t_N)$.
- `Papers.arxiv_1709_07416.b_ratio_tendsto_exp_pos`,
  `Papers.arxiv_1709_07416.b_ratio_tendsto_exp_neg`,
  `Papers.arxiv_1709_07416.exactSiteFactor_tendsto_one_of_fixed_v`,
  `Papers.arxiv_1709_07416.exactSiteFactor_tendsto_pow2_of_diverging_v`,
  `Papers.arxiv_1709_07416.exactSiteFactor_diag_tendsto`: Hyperbolic weight ratio limits along
  `Filter.comap Complex.re Filter.atTop`.
- `Papers.arxiv_1709_07416.bethe_limit_all_finite`: Decoupling to the $(N-1)$-site exact Bethe
  equations when all rapidities remain finite (Proposition 3.1, part 1).
- `Papers.arxiv_1709_07416.bethe_limit_single_divergence`,
  `Papers.arxiv_1709_07416.single_divergence_wSq_eq`,
  `Papers.arxiv_1709_07416.single_divergence_nonsingular`: Single-divergence decoupling,
  quadratic equation for $w_M^2$, and non-singularity on the generic locus (part 2).
- `Papers.arxiv_1709_07416.bethe_limit_multi_divergence`: Multiple-divergence decoupling
  between the $(N-1)$-site exact Bethe equations and the coupled system for $w_k$ (part 3).

## Source correspondence

- `ReflectingBC12.tex` Section 2.2 (lines 265–275) and Section 3 (Proposition 3.1,
  lines 288–343).
-/

public section

namespace Papers.arxiv_1709_07416

open Filter Topology
open scoped BigOperators

/-! ### Exact Bethe Ansatz Equations and Asymptotic Sector -/

/-- Boundary reflection ratio
$\frac{b(u + \xi_+ - \eta/2) b(u + \xi_- - \eta/2)}{b(u - \xi_+ + \eta/2) b(u - \xi_- + \eta/2)}$
entering the Bethe equations. -/
@[expose] noncomputable def boundaryFactor (η ξ_plus ξ_minus u : ℂ) : ℂ :=
  (b (u + ξ_plus - η / 2) * b (u + ξ_minus - η / 2)) /
    (b (u - ξ_plus + η / 2) * b (u - ξ_minus + η / 2))

/-- Definitional unfolding of `boundaryFactor`. -/
theorem boundaryFactor_def (η ξ_plus ξ_minus u : ℂ) :
    boundaryFactor η ξ_plus ξ_minus u =
      (b (u + ξ_plus - η / 2) * b (u + ξ_minus - η / 2)) /
        (b (u - ξ_plus + η / 2) * b (u - ξ_minus + η / 2)) := rfl

/-- Exact single-site inhomogeneity factor entering `exactBetheEquation` from
`doubleRowMonodromy` acting on $\Omega_+ = e_+^{\otimes N}$:
$\frac{b(u - t_i + \eta) b(-u - t_i)}{b(u - t_i) b(-u - t_i + \eta)}$. -/
@[expose] noncomputable def exactSiteFactor (η u t_i : ℂ) : ℂ :=
  (b (u - t_i + η) * b (-u - t_i)) / (b (u - t_i) * b (-u - t_i + η))

/-- Definitional unfolding of `exactSiteFactor`. -/
theorem exactSiteFactor_def (η u t_i : ℂ) :
    exactSiteFactor η u t_i =
      (b (u - t_i + η) * b (-u - t_i)) / (b (u - t_i) * b (-u - t_i + η)) := rfl

/-- Pairwise magnon scattering ratio
$\frac{b(u - v_k + \eta) b(u + v_k + \eta)}{b(u - v_k - \eta) b(u + v_k - \eta)}$. -/
@[expose] noncomputable def rapidityFactor (η u v_k : ℂ) : ℂ :=
  (b (u - v_k + η) * b (u + v_k + η)) / (b (u - v_k - η) * b (u + v_k - η))

/-- Definitional unfolding of `rapidityFactor`. -/
theorem rapidityFactor_def (η u v_k : ℂ) :
    rapidityFactor η u v_k =
      (b (u - v_k + η) * b (u + v_k + η)) / (b (u - v_k - η) * b (u + v_k - η)) := rfl

/-- Exact left-hand side of the $m$-th reflecting-boundary Bethe ansatz equation. -/
@[expose] noncomputable def exactBetheLHS (η ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) (m : Fin M) : ℂ :=
  boundaryFactor η ξ_plus ξ_minus (v m) * ∏ i : Fin N, exactSiteFactor η (v m) (t i)

/-- Definitional unfolding of `exactBetheLHS`. -/
theorem exactBetheLHS_def (η ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) (m : Fin M) :
    exactBetheLHS η ξ_plus ξ_minus t v m =
      boundaryFactor η ξ_plus ξ_minus (v m) * ∏ i : Fin N, exactSiteFactor η (v m) (t i) := rfl

/-- Right-hand side of the $m$-th Bethe ansatz equation. -/
@[expose] noncomputable def betheRHS (η : ℂ) {M : ℕ} (v : Fin M → ℂ) (m : Fin M) : ℂ :=
  ∏ k ∈ Finset.univ.erase m, rapidityFactor η (v m) (v k)

/-- Definitional unfolding of `betheRHS`. -/
theorem betheRHS_def (η : ℂ) {M : ℕ} (v : Fin M → ℂ) (m : Fin M) :
    betheRHS η v m = ∏ k ∈ Finset.univ.erase m, rapidityFactor η (v m) (v k) := rfl

/-- Exact algebraic Bethe ansatz equation for `doubleRowMonodromy` on $\Omega_+ = e_+^{\otimes N}$
at the $j$-th rapidity $v_j$:
$\frac{b(v_j + \xi_+ - \eta/2) b(v_j + \xi_- - \eta/2)}
{b(v_j - \xi_+ + \eta/2) b(v_j - \xi_- + \eta/2)}
\prod_{i=1}^N \frac{b(v_j - t_i + \eta) b(-v_j - t_i)}{b(v_j - t_i) b(-v_j - t_i + \eta)} =
\prod_{k \ne j} \frac{b(v_j - v_k + \eta) b(v_j + v_k + \eta)}
{b(v_j - v_k - \eta) b(v_j + v_k - \eta)}$. -/
@[expose] def exactBetheEquation (η ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) (j : Fin M) : Prop :=
  exactBetheLHS η ξ_plus ξ_minus t v j = betheRHS η v j

/-- Definitional unfolding of `exactBetheEquation`. -/
theorem exactBetheEquation_def (η ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) (j : Fin M) :
    exactBetheEquation η ξ_plus ξ_minus t v j ↔
      exactBetheLHS η ξ_plus ξ_minus t v j = betheRHS η v j := Iff.rfl

/-- Predicate asserting that rapidities `v : Fin M → ℂ` solve `exactBetheEquation` for all `j`. -/
@[expose] def IsExactBetheRoot (η ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) : Prop :=
  ∀ j : Fin M, exactBetheEquation η ξ_plus ξ_minus t v j

/-- Unfolding characterization of `IsExactBetheRoot`. -/
theorem isExactBetheRoot_iff (η ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) :
    IsExactBetheRoot η ξ_plus ξ_minus t v ↔
      ∀ j : Fin M, exactBetheEquation η ξ_plus ξ_minus t v j := Iff.rfl

/-- Asymptotic sector $0 < \mathrm{Re}(t_1) < \mathrm{Re}(t_2) < \cdots < \mathrm{Re}(t_N)$
for the inhomogeneities `t : Fin N → ℂ`. -/
def InAsymptoticSector {N : ℕ} (t : Fin N → ℂ) : Prop :=
  (∀ h : 0 < N, 0 < (t ⟨0, h⟩).re) ∧ ∀ ⦃i j : Fin N⦄, i < j → (t i).re < (t j).re

/-- Unfolding characterization of `InAsymptoticSector`. -/
theorem inAsymptoticSector_iff {N : ℕ} (t : Fin N → ℂ) :
    InAsymptoticSector t ↔
      (∀ h : 0 < N, 0 < (t ⟨0, h⟩).re) ∧ ∀ ⦃i j : Fin N⦄, i < j → (t i).re < (t j).re := Iff.rfl

/-- The first inhomogeneity in an asymptotic sector has positive real part. -/
theorem inAsymptoticSector_zero_re {N : ℕ} {t : Fin N → ℂ}
    (ht : InAsymptoticSector t) (hN : 0 < N) :
    0 < (t ⟨0, hN⟩).re :=
  ht.1 hN

/-- Every inhomogeneity in an asymptotic sector has positive real part. -/
theorem inAsymptoticSector_pos_re {N : ℕ} {t : Fin N → ℂ}
    (ht : InAsymptoticSector t) (i : Fin N) :
    0 < (t i).re := by
  have hN : 0 < N := Fin.pos i
  have h0 : 0 < (t ⟨0, hN⟩).re := ht.1 hN
  rcases Nat.eq_zero_or_pos i.1 with hi | hi
  · have hi0 : i = ⟨0, hN⟩ := Fin.ext hi
    rwa [hi0]
  · exact h0.trans (ht.2 (Fin.mk_lt_mk.mpr hi))

/-- Restricting an asymptotic-sector configuration to its first $N$ sites preserves
`InAsymptoticSector`. -/
theorem inAsymptoticSector_castSucc {N : ℕ} {t : Fin (N + 1) → ℂ}
    (ht : InAsymptoticSector t) :
    InAsymptoticSector (t ∘ Fin.castSucc) :=
  ⟨fun h ↦ ht.1 (Nat.lt_succ_of_lt h), fun _ _ hij ↦ ht.2 (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩

/-! ### Hyperbolic Ratio Limits as $\mathrm{Re}(z) \to +\infty$ -/

private instance : NeBot (comap Complex.re atTop) := by
  rw [Filter.comap_neBot_iff]
  intro s hs
  rw [Filter.mem_atTop_sets] at hs
  rcases hs with ⟨r, hr⟩
  exact ⟨(r : ℂ), hr r (by simp)⟩

private lemma tendsto_prod {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℂ) (g : ι → ℂ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_exp_neg_two_z_sub (α : ℂ) :
    Tendsto (fun z : ℂ ↦ Complex.exp (-2 * z - α)) (comap Complex.re atTop) (𝓝 0) := by
  rw [Complex.tendsto_exp_nhds_zero_iff]
  have hre : (fun z : ℂ ↦ (-2 * z - α).re) = fun z : ℂ ↦ (-2 : ℝ) * z.re + (-α.re) := by
    ext z
    simp [sub_eq_add_neg]
  rw [hre]
  have h1 : Tendsto (fun r : ℝ ↦ (-2 : ℝ) * r + (-α.re)) atTop atBot :=
    (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)).atBot_add tendsto_const_nhds
  exact h1.comp tendsto_comap

/-- As $\mathrm{Re}(z) \to +\infty$, $b(z + \alpha) / b(z + \beta) \to e^{\alpha - \beta}$. -/
theorem b_ratio_tendsto_exp_pos (α β : ℂ) :
    Tendsto (fun z : ℂ ↦ b (z + α) / b (z + β))
      (comap Complex.re atTop) (𝓝 (Complex.exp (α - β))) := by
  have heq : (fun z : ℂ ↦ b (z + α) / b (z + β)) =
      fun z : ℂ ↦ (Complex.exp α - Complex.exp (-2 * z - α)) /
        (Complex.exp β - Complex.exp (-2 * z - β)) := by
    ext z
    simp only [b_eq_exp_sub]
    have hz : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
    have hnum : Complex.exp (z + α) - Complex.exp (-(z + α)) =
        Complex.exp z * (Complex.exp α - Complex.exp (-2 * z - α)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; ring
    have hden : Complex.exp (z + β) - Complex.exp (-(z + β)) =
        Complex.exp z * (Complex.exp β - Complex.exp (-2 * z - β)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; ring
    rw [hnum, hden]
    field_simp
  rw [heq]
  have h1 : Tendsto (fun z : ℂ ↦ Complex.exp α - Complex.exp (-2 * z - α))
      (comap Complex.re atTop) (𝓝 (Complex.exp α - 0)) :=
    tendsto_const_nhds.sub (tendsto_exp_neg_two_z_sub α)
  have h2 : Tendsto (fun z : ℂ ↦ Complex.exp β - Complex.exp (-2 * z - β))
      (comap Complex.re atTop) (𝓝 (Complex.exp β - 0)) :=
    tendsto_const_nhds.sub (tendsto_exp_neg_two_z_sub β)
  have hdiv := h1.div h2 (by simp [Complex.exp_ne_zero β])
  have hlim : (Complex.exp α - 0) / (Complex.exp β - 0) = Complex.exp (α - β) := by
    rw [sub_zero, sub_zero, Complex.exp_sub]
  rwa [hlim] at hdiv

/-- As $\mathrm{Re}(z) \to +\infty$, $b(-z + \alpha) / b(-z + \beta) \to e^{\beta - \alpha}$. -/
theorem b_ratio_tendsto_exp_neg (α β : ℂ) :
    Tendsto (fun z : ℂ ↦ b (-z + α) / b (-z + β))
      (comap Complex.re atTop) (𝓝 (Complex.exp (β - α))) := by
  have heq : (fun z : ℂ ↦ b (-z + α) / b (-z + β)) =
      fun z : ℂ ↦ b (z + (-α)) / b (z + (-β)) := by
    ext z
    have h1 : -z + α = -(z + (-α)) := by ring
    have h2 : -z + β = -(z + (-β)) := by ring
    rw [h1, h2, b_neg, b_neg, neg_div_neg_eq]
  rw [heq]
  have hlim := b_ratio_tendsto_exp_pos (-α) (-β)
  have hexp : Complex.exp (-α - -β) = Complex.exp (β - α) := by
    congr 1
    ring
  rwa [hexp] at hlim

/-- As $\mathrm{Re}(z) \to +\infty$, $b(2z + \alpha) / b(2z + \beta) \to e^{\alpha - \beta}$. -/
theorem b_ratio_two_mul_tendsto_exp_pos (α β : ℂ) :
    Tendsto (fun z : ℂ ↦ b (2 * z + α) / b (2 * z + β))
      (comap Complex.re atTop) (𝓝 (Complex.exp (α - β))) := by
  have htwo : Tendsto (fun z : ℂ ↦ (2 : ℂ) * z)
      (comap Complex.re atTop) (comap Complex.re atTop) := by
    rw [tendsto_comap_iff]
    have hre : (Complex.re ∘ fun z : ℂ ↦ (2 : ℂ) * z) = fun z : ℂ ↦ (2 : ℝ) * z.re := by
      ext z
      simp
    rw [hre]
    exact (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_comap
  exact (b_ratio_tendsto_exp_pos α β).comp htwo

/-- For fixed $v, \eta$, the exact single-site factor `exactSiteFactor η v t_N` tends to $1$
as $\mathrm{Re}(t_N) \to +\infty$. -/
theorem exactSiteFactor_tendsto_one_of_fixed_v (η v : ℂ) :
    Tendsto (fun t_N : ℂ ↦ exactSiteFactor η v t_N)
      (comap Complex.re atTop) (𝓝 1) := by
  have heq : (fun t_N : ℂ ↦ exactSiteFactor η v t_N) =
      fun t_N : ℂ ↦ (b (-t_N + (v + η)) / b (-t_N + v)) *
        (b (-t_N + (-v)) / b (-t_N + (-v + η))) := by
    ext t_N
    simp only [exactSiteFactor_def]
    have h1 : v - t_N + η = -t_N + (v + η) := by ring
    have h2 : v - t_N = -t_N + v := by ring
    have h3 : -v - t_N = -t_N + (-v) := by ring
    have h4 : -v - t_N + η = -t_N + (-v + η) := by ring
    rw [h1, h4, h2, h3, div_mul_div_comm]
  rw [heq]
  have h1 := b_ratio_tendsto_exp_neg (v + η) v
  have h2 := b_ratio_tendsto_exp_neg (-v) (-v + η)
  have hmul := h1.mul h2
  have hexp : Complex.exp (v - (v + η)) * Complex.exp ((-v + η) - (-v)) = 1 := by
    rw [← Complex.exp_add]
    have : v - (v + η) + ((-v + η) - (-v)) = 0 := by ring
    rw [this, Complex.exp_zero]
  rwa [hexp] at hmul

/-- As $\mathrm{Re}(z) \to +\infty$ with shift $c$, the boundary reflection factor tends to
$e^{2\xi_+ + 2\xi_-} q^{-2}$ where $q = e^\eta$. -/
theorem boundaryFactor_tendsto (η ξ_plus ξ_minus c : ℂ) :
    Tendsto (fun z : ℂ ↦ boundaryFactor η ξ_plus ξ_minus (z + c))
      (comap Complex.re atTop)
      (𝓝 (Complex.exp (2 * ξ_plus + 2 * ξ_minus) * (Complex.exp η)⁻¹ ^ 2)) := by
  have heq : (fun z : ℂ ↦ boundaryFactor η ξ_plus ξ_minus (z + c)) =
      fun z : ℂ ↦ (b (z + (c + ξ_plus - η / 2)) / b (z + (c - ξ_plus + η / 2))) *
        (b (z + (c + ξ_minus - η / 2)) / b (z + (c - ξ_minus + η / 2))) := by
    ext z
    simp only [boundaryFactor_def]
    have h1 : z + c + ξ_plus - η / 2 = z + (c + ξ_plus - η / 2) := by ring
    have h2 : z + c - ξ_plus + η / 2 = z + (c - ξ_plus + η / 2) := by ring
    have h3 : z + c + ξ_minus - η / 2 = z + (c + ξ_minus - η / 2) := by ring
    have h4 : z + c - ξ_minus + η / 2 = z + (c - ξ_minus + η / 2) := by ring
    rw [h1, h2, h3, h4, div_mul_div_comm]
  rw [heq]
  have h1 := b_ratio_tendsto_exp_pos (c + ξ_plus - η / 2) (c - ξ_plus + η / 2)
  have h2 := b_ratio_tendsto_exp_pos (c + ξ_minus - η / 2) (c - ξ_minus + η / 2)
  have hmul := h1.mul h2
  have hexp : Complex.exp ((c + ξ_plus - η / 2) - (c - ξ_plus + η / 2)) *
      Complex.exp ((c + ξ_minus - η / 2) - (c - ξ_minus + η / 2)) =
      Complex.exp (2 * ξ_plus + 2 * ξ_minus) * (Complex.exp η)⁻¹ ^ 2 := by
    rw [← Complex.exp_add, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  rwa [hexp] at hmul

/-- For fixed $t_i$, `exactSiteFactor η (z + c) t_i → q^2` ($q = e^\eta$) as
$\mathrm{Re}(z) \to +\infty$. -/
theorem exactSiteFactor_tendsto_pow2_of_diverging_v (η c t_i : ℂ) :
    Tendsto (fun z : ℂ ↦ exactSiteFactor η (z + c) t_i)
      (comap Complex.re atTop) (𝓝 (Complex.exp η ^ 2)) := by
  have heq : (fun z : ℂ ↦ exactSiteFactor η (z + c) t_i) =
      fun z : ℂ ↦ (b (z + (c - t_i + η)) / b (z + (c - t_i))) *
        (b (z + (c + t_i)) / b (z + (c + t_i - η))) := by
    ext z
    simp only [exactSiteFactor_def]
    have h1 : z + c - t_i + η = z + (c - t_i + η) := by ring
    have h2 : z + c - t_i = z + (c - t_i) := by ring
    have h3 : -(z + c) - t_i = -(z + (c + t_i)) := by ring
    have h4 : -(z + c) - t_i + η = -(z + (c + t_i - η)) := by ring
    rw [h1, h4, h2, h3, b_neg, b_neg, div_mul_div_comm]
    rw [mul_neg, mul_neg, neg_div_neg_eq]
  rw [heq]
  have h1 := b_ratio_tendsto_exp_pos (c - t_i + η) (c - t_i)
  have h2 := b_ratio_tendsto_exp_pos (c + t_i) (c + t_i - η)
  have hmul := h1.mul h2
  have hexp : Complex.exp ((c - t_i + η) - (c - t_i)) *
      Complex.exp ((c + t_i) - (c + t_i - η)) = Complex.exp η ^ 2 := by
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    ring
  rwa [hexp] at hmul

/-- Exponential ratio identity
$\frac{b(c + \eta)}{b(c - \eta)} = \frac{w q - w^{-1} q^{-1}}{w q^{-1} - w^{-1} q}$
for $w = e^c$ and $q = e^\eta$. -/
theorem b_shift_ratio_eq_exp (c η w q : ℂ) (hw : w = Complex.exp c) (hq : q = Complex.exp η) :
    b (c + η) / b (c - η) = (w * q - w⁻¹ * q⁻¹) / (w * q⁻¹ - w⁻¹ * q) := by
  subst hw hq
  simp only [b_eq_exp_sub, sub_eq_add_neg, Complex.exp_add, neg_add, Complex.exp_neg]
  field_simp

/-- Exponential ratio identity
$\frac{b(c + \eta)}{b(c)} = \frac{w q - w^{-1} q^{-1}}{w - w^{-1}}$
for $w = e^c$ and $q = e^\eta$. -/
theorem b_exact_shift_ratio_eq_exp (c η w q : ℂ) (hw : w = Complex.exp c)
    (hq : q = Complex.exp η) :
    b (c + η) / b c = (w * q - w⁻¹ * q⁻¹) / (w - w⁻¹) := by
  subst hw hq
  simp only [b_eq_exp_sub, sub_eq_add_neg, Complex.exp_add, neg_add, Complex.exp_neg]
  simp [div_div_div_cancel_right₀]

/-- Diagonal exact site factor limit when $v_m = z + c$ and $t_N = z$ as
$\mathrm{Re}(z) \to +\infty$. -/
theorem exactSiteFactor_diag_tendsto (η c w q : ℂ)
    (hw : w = Complex.exp c) (hq : q = Complex.exp η) :
    Tendsto (fun z : ℂ ↦ exactSiteFactor η (z + c) z)
      (comap Complex.re atTop)
      (𝓝 (q * ((w * q - w⁻¹ * q⁻¹) / (w - w⁻¹)))) := by
  have heq : (fun z : ℂ ↦ exactSiteFactor η (z + c) z) =
      fun z : ℂ ↦ ((w * q - w⁻¹ * q⁻¹) / (w - w⁻¹)) *
        (b (2 * z + c) / b (2 * z + (c - η))) := by
    ext z
    simp only [exactSiteFactor_def]
    have h1 : z + c - z + η = c + η := by ring
    have h2 : z + c - z = c := by ring
    have h3 : -(z + c) - z = -(2 * z + c) := by ring
    have h4 : -(z + c) - z + η = -(2 * z + (c - η)) := by ring
    rw [h1, h2, h4, h3, b_neg, b_neg, mul_neg, mul_neg, neg_div_neg_eq, ← div_mul_div_comm,
      b_exact_shift_ratio_eq_exp c η w q hw hq, div_mul_div_comm]
  rw [heq]
  have hlim := b_ratio_two_mul_tendsto_exp_pos c (c - η)
  have hexp : Complex.exp (c - (c - η)) = q := by
    rw [hq]
    congr 1
    ring
  rw [hexp] at hlim
  have hmul := (tendsto_const_nhds (x := (w * q - w⁻¹ * q⁻¹) / (w - w⁻¹))).mul hlim
  have hcomm : ((w * q - w⁻¹ * q⁻¹) / (w - w⁻¹)) * q =
      q * ((w * q - w⁻¹ * q⁻¹) / (w - w⁻¹)) := by ring
  rwa [hcomm] at hmul

/-- When the second rapidity diverges ($v_k = z + c$), `rapidityFactor η v_m (z + c) → 1`
as $\mathrm{Re}(z) \to +\infty$. -/
theorem rapidityFactor_tendsto_one_of_right_diverging (η v_m c : ℂ) :
    Tendsto (fun z : ℂ ↦ rapidityFactor η v_m (z + c))
      (comap Complex.re atTop) (𝓝 1) := by
  have heq : (fun z : ℂ ↦ rapidityFactor η v_m (z + c)) =
      fun z : ℂ ↦ (b (-z + (v_m - c + η)) / b (-z + (v_m - c - η))) *
        (b (z + (v_m + c + η)) / b (z + (v_m + c - η))) := by
    ext z
    simp only [rapidityFactor_def]
    have h1 : v_m - (z + c) + η = -z + (v_m - c + η) := by ring
    have h2 : v_m - (z + c) - η = -z + (v_m - c - η) := by ring
    have h3 : v_m + (z + c) + η = z + (v_m + c + η) := by ring
    have h4 : v_m + (z + c) - η = z + (v_m + c - η) := by ring
    rw [h1, h2, h3, h4, div_mul_div_comm]
  rw [heq]
  have h1 := b_ratio_tendsto_exp_neg (v_m - c + η) (v_m - c - η)
  have h2 := b_ratio_tendsto_exp_pos (v_m + c + η) (v_m + c - η)
  have hmul := h1.mul h2
  have hexp : Complex.exp ((v_m - c - η) - (v_m - c + η)) *
      Complex.exp ((v_m + c + η) - (v_m + c - η)) = 1 := by
    rw [← Complex.exp_add]
    have : (v_m - c - η) - (v_m - c + η) + ((v_m + c + η) - (v_m + c - η)) = 0 := by ring
    rw [this, Complex.exp_zero]
  rwa [hexp] at hmul

/-- When the first rapidity diverges ($v_m = z + c$), `rapidityFactor η (z + c) v_k → q^4`
as $\mathrm{Re}(z) \to +\infty$. -/
theorem rapidityFactor_tendsto_pow4_of_left_diverging (η c v_k : ℂ) :
    Tendsto (fun z : ℂ ↦ rapidityFactor η (z + c) v_k)
      (comap Complex.re atTop) (𝓝 (Complex.exp η ^ 4)) := by
  have heq : (fun z : ℂ ↦ rapidityFactor η (z + c) v_k) =
      fun z : ℂ ↦ (b (z + (c - v_k + η)) / b (z + (c - v_k - η))) *
        (b (z + (c + v_k + η)) / b (z + (c + v_k - η))) := by
    ext z
    simp only [rapidityFactor_def]
    have h1 : z + c - v_k + η = z + (c - v_k + η) := by ring
    have h2 : z + c - v_k - η = z + (c - v_k - η) := by ring
    have h3 : z + c + v_k + η = z + (c + v_k + η) := by ring
    have h4 : z + c + v_k - η = z + (c + v_k - η) := by ring
    rw [h1, h2, h3, h4, div_mul_div_comm]
  rw [heq]
  have h1 := b_ratio_tendsto_exp_pos (c - v_k + η) (c - v_k - η)
  have h2 := b_ratio_tendsto_exp_pos (c + v_k + η) (c + v_k - η)
  have hmul := h1.mul h2
  have hexp : Complex.exp ((c - v_k + η) - (c - v_k - η)) *
      Complex.exp ((c + v_k + η) - (c + v_k - η)) = Complex.exp η ^ 4 := by
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    ring
  rwa [hexp] at hmul

/-- When both rapidities diverge ($v_k = z + c_k$ and $v_j = z + c_j$),
`rapidityFactor η (z + c_k) (z + c_j)` tends to
$q^2 \frac{w_k w_j^{-1} q - w_k^{-1} w_j q^{-1}}{w_k w_j^{-1} q^{-1} - w_k^{-1} w_j q}$
as $\mathrm{Re}(z) \to +\infty$. -/
theorem rapidityFactor_both_diverging_tendsto (η c_k c_j w_k w_j q : ℂ)
    (hw_k : w_k = Complex.exp c_k) (hw_j : w_j = Complex.exp c_j) (hq : q = Complex.exp η) :
    Tendsto (fun z : ℂ ↦ rapidityFactor η (z + c_k) (z + c_j))
      (comap Complex.re atTop)
      (𝓝 (q ^ 2 * ((w_k * w_j⁻¹ * q - w_k⁻¹ * w_j * q⁻¹) /
        (w_k * w_j⁻¹ * q⁻¹ - w_k⁻¹ * w_j * q)))) := by
  have hw_ratio : w_k * w_j⁻¹ = Complex.exp (c_k - c_j) := by
    rw [hw_k, hw_j, ← Complex.exp_neg, ← Complex.exp_add, sub_eq_add_neg]
  have hw_inv_ratio : (w_k * w_j⁻¹)⁻¹ = w_k⁻¹ * w_j := by
    rw [mul_inv, inv_inv]
  have heq : (fun z : ℂ ↦ rapidityFactor η (z + c_k) (z + c_j)) =
      fun z : ℂ ↦ ((w_k * w_j⁻¹ * q - w_k⁻¹ * w_j * q⁻¹) /
        (w_k * w_j⁻¹ * q⁻¹ - w_k⁻¹ * w_j * q)) *
        (b (2 * z + (c_k + c_j + η)) / b (2 * z + (c_k + c_j - η))) := by
    ext z
    simp only [rapidityFactor_def]
    have h1 : (z + c_k) - (z + c_j) + η = (c_k - c_j) + η := by ring
    have h2 : (z + c_k) - (z + c_j) - η = (c_k - c_j) - η := by ring
    have h3 : (z + c_k) + (z + c_j) + η = 2 * z + (c_k + c_j + η) := by ring
    have h4 : (z + c_k) + (z + c_j) - η = 2 * z + (c_k + c_j - η) := by ring
    rw [h1, h2, h3, h4, ← div_mul_div_comm,
      b_shift_ratio_eq_exp (c_k - c_j) η (w_k * w_j⁻¹) q hw_ratio hq, hw_inv_ratio]
  rw [heq]
  have hlim := b_ratio_two_mul_tendsto_exp_pos (c_k + c_j + η) (c_k + c_j - η)
  have hexp : Complex.exp ((c_k + c_j + η) - (c_k + c_j - η)) = q ^ 2 := by
    rw [hq, ← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hexp] at hlim
  have hmul := (tendsto_const_nhds
    (x := (w_k * w_j⁻¹ * q - w_k⁻¹ * w_j * q⁻¹) / (w_k * w_j⁻¹ * q⁻¹ - w_k⁻¹ * w_j * q))).mul hlim
  have hcomm : ((w_k * w_j⁻¹ * q - w_k⁻¹ * w_j * q⁻¹) /
      (w_k * w_j⁻¹ * q⁻¹ - w_k⁻¹ * w_j * q)) * q ^ 2 =
      q ^ 2 * ((w_k * w_j⁻¹ * q - w_k⁻¹ * w_j * q⁻¹) /
        (w_k * w_j⁻¹ * q⁻¹ - w_k⁻¹ * w_j * q)) := by ring
  rwa [hcomm] at hmul

/-! ### Proposition 3.1 Part 1: All Rapidities Finite -/

/-- As $\mathrm{Re}(t_N) \to +\infty$ with all rapidities $v_0, \dots, v_{M-1}$ fixed, the
$m$-th exact Bethe LHS on the $(N+1)$-site chain `Fin.snoc t t_N` converges to the $m$-th exact
Bethe LHS on the $N$-site chain `t`. -/
theorem exactBetheLHS_all_finite_tendsto (η ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) (m : Fin M) :
    Tendsto (fun t_N : ℂ ↦ exactBetheLHS η ξ_plus ξ_minus (Fin.snoc t t_N) v m)
      (comap Complex.re atTop) (𝓝 (exactBetheLHS η ξ_plus ξ_minus t v m)) := by
  have heq : (fun t_N : ℂ ↦ exactBetheLHS η ξ_plus ξ_minus (Fin.snoc t t_N) v m) =
      fun t_N : ℂ ↦ exactBetheLHS η ξ_plus ξ_minus t v m * exactSiteFactor η (v m) t_N := by
    ext t_N
    simp only [exactBetheLHS_def, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    ring
  rw [heq]
  have hmul := (tendsto_const_nhds (x := exactBetheLHS η ξ_plus ξ_minus t v m)).mul
    (exactSiteFactor_tendsto_one_of_fixed_v η (v m))
  rwa [mul_one] at hmul

/-- **Proposition 3.1, Part 1 (`ReflectingBC12.tex:296, 307-311`)**:
When all rapidities $v_0, \dots, v_{M-1}$ remain fixed as $\mathrm{Re}(t_N) \to +\infty$, the
limiting exact Bethe equations hold if and only if `v` satisfies `IsExactBetheRoot` on the
length-$N$ chain `t` (with $t_N$ removed). -/
theorem bethe_limit_all_finite (η ξ_plus ξ_minus : ℂ) {N M : ℕ}
    (t : Fin N → ℂ) (v : Fin M → ℂ) (L_lhs L_rhs : Fin M → ℂ)
    (hLHS : ∀ m : Fin M,
      Tendsto (fun t_N : ℂ ↦ exactBetheLHS η ξ_plus ξ_minus (Fin.snoc t t_N) v m)
        (comap Complex.re atTop) (𝓝 (L_lhs m)))
    (hRHS : ∀ m : Fin M,
      Tendsto (fun _ : ℂ ↦ betheRHS η v m)
        (comap Complex.re atTop) (𝓝 (L_rhs m))) :
    (∀ m : Fin M, L_lhs m = L_rhs m) ↔ IsExactBetheRoot η ξ_plus ξ_minus t v := by
  have hL : ∀ m : Fin M, L_lhs m = exactBetheLHS η ξ_plus ξ_minus t v m := fun m ↦
    tendsto_nhds_unique (hLHS m) (exactBetheLHS_all_finite_tendsto η ξ_plus ξ_minus t v m)
  have hR : ∀ m : Fin M, L_rhs m = betheRHS η v m := fun m ↦
    tendsto_nhds_unique (hRHS m) tendsto_const_nhds
  simp only [IsExactBetheRoot, exactBetheEquation_def, hL, hR]

/-! ### Finset Product Splitting Helpers for `Fin.append` -/

private lemma prod_erase_castAdd {M K : ℕ} (g : Fin (M + K) → ℂ) (m : Fin M) :
    (∏ i ∈ Finset.univ.erase (Fin.castAdd K m), g i) =
      (∏ i ∈ Finset.univ.erase m, g (Fin.castAdd K i)) * (∏ j : Fin K, g (Fin.natAdd M j)) := by
  have hne : ∀ (a : Fin M) (b : Fin K), Fin.natAdd M b ≠ Fin.castAdd K a := by
    intro a b h
    have hv := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    have ha := a.2
    omega
  have hdisj : Disjoint ((Finset.univ.erase m).image (Fin.castAdd K))
      (Finset.univ.image (Fin.natAdd M)) := by
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b, _, h⟩
    exact hne a b h
  have herase : (Finset.univ.erase (Fin.castAdd K m) : Finset (Fin (M + K))) =
      (Finset.univ.erase m).image (Fin.castAdd K) ∪ Finset.univ.image (Fin.natAdd M) := by
    ext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simp [Fin.castAdd_inj, hne a]
    · simp [hne _ b]
  rw [herase, Finset.prod_union hdisj,
    Finset.prod_image (by intro a _ b _ h; exact Fin.castAdd_inj.mp h),
    Finset.prod_image (by
      intro a _ b _ h
      have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd] at hv
      exact Fin.ext (by omega))]

private lemma prod_erase_natAdd {M K : ℕ} (g : Fin (M + K) → ℂ) (k : Fin K) :
    (∏ i ∈ Finset.univ.erase (Fin.natAdd M k), g i) =
      (∏ i : Fin M, g (Fin.castAdd K i)) * (∏ j ∈ Finset.univ.erase k, g (Fin.natAdd M j)) := by
  have hne : ∀ (a : Fin M) (b : Fin K), Fin.natAdd M b ≠ Fin.castAdd K a := by
    intro a b h
    have hv := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    have ha := a.2
    omega
  have hinj : ∀ {a b : Fin K}, Fin.natAdd M a = Fin.natAdd M b → a = b := by
    intro a b h
    have hv := congrArg Fin.val h
    simp only [Fin.val_natAdd] at hv
    exact Fin.ext (by omega)
  have hdisj : Disjoint (Finset.univ.image (Fin.castAdd K))
      ((Finset.univ.erase k).image (Fin.natAdd M)) := by
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b, _, h⟩
    exact hne a b h
  have herase : (Finset.univ.erase (Fin.natAdd M k) : Finset (Fin (M + K))) =
      Finset.univ.image (Fin.castAdd K) ∪ (Finset.univ.erase k).image (Fin.natAdd M) := by
    ext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simp [(hne a k).symm]
    · have hinj_iff : ∀ {a b : Fin K}, Fin.natAdd M a = Fin.natAdd M b ↔ a = b :=
        fun {_ _} ↦ ⟨hinj, congrArg _⟩
      simp [(hne _ b).symm, hinj_iff]
  rw [herase, Finset.prod_union hdisj,
    Finset.prod_image (by intro a _ b _ h; exact Fin.castAdd_inj.mp h),
    Finset.prod_image (by intro a _ b _ h; exact hinj h)]

/-! ### Proposition 3.1 Part 2: Single Diverging Rapidity -/

/-- **Proposition 3.1, Part 2 (`ReflectingBC12.tex:297-300, 313-321`)**:
When $v_M = t_N + c$ ($e^{v_M - t_N} = w_M = e^c$) diverges with $t_N$ while
$v_0, \dots, v_{M-1}$ remain fixed as $\mathrm{Re}(t_N) \to +\infty$:
1. The exact Bethe equations for $m < M$ converge to the $M$-rapidity exact Bethe equations on the
   $N$-site chain `t`.
2. The exact Bethe equation for the diverging rapidity $m = M$ converges on the LHS to
   $e^{2\xi_+ + 2\xi_-} q^{-2} q^{2N} \bigl(q \frac{w_M q - w_M^{-1} q^{-1}}{w_M - w_M^{-1}}\bigr)$
   and on the RHS to $q^{4M}$ ($q = e^\eta$). -/
theorem bethe_limit_single_divergence (η ξ_plus ξ_minus c w_M q : ℂ)
    (hw : w_M = Complex.exp c) (hq : q = Complex.exp η)
    {N M : ℕ} (t : Fin N → ℂ) (v : Fin M → ℂ) :
    (∀ m : Fin M,
      Tendsto (fun t_N : ℂ ↦
          exactBetheLHS η ξ_plus ξ_minus (Fin.snoc t t_N) (Fin.snoc v (t_N + c))
            (Fin.castSucc m))
        (comap Complex.re atTop) (𝓝 (exactBetheLHS η ξ_plus ξ_minus t v m)) ∧
      Tendsto (fun t_N : ℂ ↦
          betheRHS η (Fin.snoc v (t_N + c)) (Fin.castSucc m))
        (comap Complex.re atTop) (𝓝 (betheRHS η v m))) ∧
    (Tendsto (fun t_N : ℂ ↦
        exactBetheLHS η ξ_plus ξ_minus (Fin.snoc t t_N) (Fin.snoc v (t_N + c)) (Fin.last M))
      (comap Complex.re atTop)
      (𝓝 (Complex.exp (2 * ξ_plus + 2 * ξ_minus) * q⁻¹ ^ 2 * q ^ (2 * N) *
        (q * ((w_M * q - w_M⁻¹ * q⁻¹) / (w_M - w_M⁻¹))))) ∧
     Tendsto (fun t_N : ℂ ↦
        betheRHS η (Fin.snoc v (t_N + c)) (Fin.last M))
      (comap Complex.re atTop) (𝓝 (q ^ (4 * M)))) := by
  refine ⟨fun m ↦ ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have heq : (fun t_N : ℂ ↦
        exactBetheLHS η ξ_plus ξ_minus (Fin.snoc t t_N) (Fin.snoc v (t_N + c))
          (Fin.castSucc m)) =
        fun t_N : ℂ ↦ exactBetheLHS η ξ_plus ξ_minus (Fin.snoc t t_N) v m := by
      ext t_N
      simp only [exactBetheLHS_def, Fin.snoc_castSucc]
    rw [heq]
    exact exactBetheLHS_all_finite_tendsto η ξ_plus ξ_minus t v m
  · have heq : (fun t_N : ℂ ↦ betheRHS η (Fin.snoc v (t_N + c)) (Fin.castSucc m)) =
        fun t_N : ℂ ↦ betheRHS η v m * rapidityFactor η (v m) (t_N + c) := by
      ext t_N
      simp only [betheRHS_def, Fin.snoc_castSucc]
      have hm : m.1 < M := m.2
      have herase : (Finset.univ.erase (Fin.castSucc m) : Finset (Fin (M + 1))) =
          insert (Fin.last M) ((Finset.univ.erase m).image Fin.castSucc) := by
        ext k
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simp [Fin.ext_iff]
          omega
        · simp [Fin.castSucc_inj]
      have hnotMem : Fin.last M ∉ (Finset.univ.erase m).image Fin.castSucc := by
        simp [Fin.ext_iff]
        omega
      rw [herase, Finset.prod_insert hnotMem,
        Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)]
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      ring
    rw [heq]
    have hmul := (tendsto_const_nhds (x := betheRHS η v m)).mul
      (rapidityFactor_tendsto_one_of_right_diverging η (v m) c)
    rwa [mul_one] at hmul
  · have heq : (fun t_N : ℂ ↦
        exactBetheLHS η ξ_plus ξ_minus (Fin.snoc t t_N) (Fin.snoc v (t_N + c)) (Fin.last M)) =
        fun t_N : ℂ ↦
          boundaryFactor η ξ_plus ξ_minus (t_N + c) *
            (∏ i : Fin N, exactSiteFactor η (t_N + c) (t i)) *
            exactSiteFactor η (t_N + c) t_N := by
      ext t_N
      simp only [exactBetheLHS_def, Fin.snoc_last, Fin.prod_univ_castSucc, Fin.snoc_castSucc]
      ring
    rw [heq]
    have hb := boundaryFactor_tendsto η ξ_plus ξ_minus c
    have hsites : Tendsto (fun t_N : ℂ ↦ ∏ i : Fin N, exactSiteFactor η (t_N + c) (t i))
        (comap Complex.re atTop) (𝓝 (q ^ (2 * N))) := by
      have hp := tendsto_prod Finset.univ (fun i t_N ↦ exactSiteFactor η (t_N + c) (t i))
        (fun _ ↦ Complex.exp η ^ 2) fun i _ ↦
          exactSiteFactor_tendsto_pow2_of_diverging_v η c (t i)
      have hconst : (∏ _i : Fin N, Complex.exp η ^ 2) = q ^ (2 * N) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm, hq]
      rwa [hconst] at hp
    have hdiag := exactSiteFactor_diag_tendsto η c w_M q hw hq
    have hlim : Complex.exp (2 * ξ_plus + 2 * ξ_minus) * q⁻¹ ^ 2 * q ^ (2 * N) *
        (q * ((w_M * q - w_M⁻¹ * q⁻¹) / (w_M - w_M⁻¹))) =
        Complex.exp (2 * ξ_plus + 2 * ξ_minus) * (Complex.exp η)⁻¹ ^ 2 * q ^ (2 * N) *
          (q * ((w_M * q - w_M⁻¹ * q⁻¹) / (w_M - w_M⁻¹))) := by
      rw [← hq]
    rw [hlim]
    exact (hb.mul hsites).mul hdiag
  · have heq : (fun t_N : ℂ ↦ betheRHS η (Fin.snoc v (t_N + c)) (Fin.last M)) =
        fun t_N : ℂ ↦ ∏ k : Fin M, rapidityFactor η (t_N + c) (v k) := by
      ext t_N
      simp only [betheRHS_def, Fin.snoc_last]
      have herase : (Finset.univ.erase (Fin.last M) : Finset (Fin (M + 1))) =
          Finset.univ.image Fin.castSucc := by
        ext k
        refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp [Fin.ext_iff]
      rw [herase, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)]
      simp only [Fin.snoc_castSucc]
    rw [heq]
    have hp := tendsto_prod Finset.univ (fun k t_N ↦ rapidityFactor η (t_N + c) (v k))
      (fun _ ↦ Complex.exp η ^ 4) fun k _ ↦
        rapidityFactor_tendsto_pow4_of_left_diverging η c (v k)
    have hconst : (∏ _k : Fin M, Complex.exp η ^ 4) = q ^ (4 * M) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm, hq]
    rwa [hconst] at hp

/-- General algebraic equivalence between the asymptotic single-divergence equation
$C q^{-2} q^P \bigl(q \frac{w q - w^{-1} q^{-1}}{w - w^{-1}}\bigr) = q^{4M}$ and the quadratic
equation $w^2 = \frac{q^{4M + 2} - C q^P}{q^{4M + 2} - C q^{P + 2}}$. -/
theorem single_divergence_wSq_eq_general (C q w : ℂ) (M P : ℕ)
    (hq : q ≠ 0) (hw : w ≠ 0) (hden1 : w - w⁻¹ ≠ 0)
    (hden2 : q ^ (4 * M + 2) - C * q ^ (P + 2) ≠ 0) :
    C * q⁻¹ ^ 2 * q ^ P * (q * ((w * q - w⁻¹ * q⁻¹) / (w - w⁻¹))) = q ^ (4 * M) ↔
      w ^ 2 = (q ^ (4 * M + 2) - C * q ^ P) / (q ^ (4 * M + 2) - C * q ^ (P + 2)) := by
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hden1' : w ^ 2 - 1 ≠ 0 := by
    intro h0
    apply hden1
    have hw1 : w * (w - w⁻¹) = w ^ 2 - 1 := by field_simp
    rw [h0] at hw1
    exact (mul_eq_zero.mp hw1).resolve_left hw
  have hratio : (w * q - w⁻¹ * q⁻¹) / (w - w⁻¹) = (w ^ 2 * q - q⁻¹) / (w ^ 2 - 1) := by
    rw [div_eq_div_iff hden1 hden1']
    field_simp
  rw [hratio]
  have hLHS :
      C * q⁻¹ ^ 2 * q ^ P * (q * ((w ^ 2 * q - q⁻¹) / (w ^ 2 - 1))) =
        (C * q ^ P * (w ^ 2 * q ^ 2 - 1)) / (q ^ 2 * (w ^ 2 - 1)) := by
    field_simp
  rw [hLHS, div_eq_iff (mul_ne_zero hq2 hden1'), eq_div_iff hden2]
  have hpowM : q ^ (4 * M + 2) = q ^ (4 * M) * q ^ 2 := pow_add q (4 * M) 2
  have hpowP : q ^ (P + 2) = q ^ P * q ^ 2 := pow_add q P 2
  rw [hpowM, hpowP]
  constructor <;> intro h <;> linear_combination -h

/-- Exact quadratic equation for $w_M^2$ from the asymptotic limit of the $(N+1)$-site,
$(M+1)$-rapidity exact Bethe equation ($N$ remaining sites, $M$ remaining finite rapidities,
exponent $P = 2N$). -/
theorem single_divergence_wSq_eq (η ξ_plus ξ_minus w_M q : ℂ) (hq : q = Complex.exp η)
    (N M : ℕ) (hw : w_M ≠ 0) (hden1 : w_M - w_M⁻¹ ≠ 0)
    (hden2 : q ^ (4 * M + 2) - Complex.exp (2 * ξ_plus + 2 * ξ_minus) * q ^ (2 * N + 2) ≠ 0) :
    Complex.exp (2 * ξ_plus + 2 * ξ_minus) * q⁻¹ ^ 2 * q ^ (2 * N) *
        (q * ((w_M * q - w_M⁻¹ * q⁻¹) / (w_M - w_M⁻¹))) = q ^ (4 * M) ↔
      w_M ^ 2 =
        (q ^ (4 * M + 2) - Complex.exp (2 * ξ_plus + 2 * ξ_minus) * q ^ (2 * N)) /
          (q ^ (4 * M + 2) - Complex.exp (2 * ξ_plus + 2 * ξ_minus) * q ^ (2 * N + 2)) := by
  have hq0 : q ≠ 0 := hq ▸ Complex.exp_ne_zero η
  exact single_divergence_wSq_eq_general (Complex.exp (2 * ξ_plus + 2 * ξ_minus)) q w_M M (2 * N)
    hq0 hw hden1 hden2

/-- Non-singularity and existence of two opposite nonzero roots $\pm w_M$ on the generic
parameter locus (`q ^ (4 * M + 2) ≠ C * q ^ (P + 2)` and `q ^ (4 * M + 2) ≠ C * q ^ P`), with
$w_M^2 \neq 1$ and $w_M q - w_M^{-1} q^{-1} \neq 0$. -/
theorem single_divergence_nonsingular_general (C q : ℂ) (M P : ℕ)
    (hq : q ≠ 0) (hC : C ≠ 0) (hq2 : q ^ 2 ≠ 1)
    (hreg_den : q ^ (4 * M + 2) ≠ C * q ^ (P + 2))
    (hreg_num : q ^ (4 * M + 2) ≠ C * q ^ P) :
    q ^ (4 * M + 2) - C * q ^ (P + 2) ≠ 0 ∧
    ∃ w_M : ℂ, w_M ≠ 0 ∧ -w_M ≠ 0 ∧
      w_M - w_M⁻¹ ≠ 0 ∧ (-w_M) - (-w_M)⁻¹ ≠ 0 ∧
      w_M * q - w_M⁻¹ * q⁻¹ ≠ 0 ∧
      w_M ^ 2 = (q ^ (4 * M + 2) - C * q ^ P) / (q ^ (4 * M + 2) - C * q ^ (P + 2)) ∧
      (-w_M) ^ 2 = (q ^ (4 * M + 2) - C * q ^ P) / (q ^ (4 * M + 2) - C * q ^ (P + 2)) ∧
      C * q⁻¹ ^ 2 * q ^ P * (q * ((w_M * q - w_M⁻¹ * q⁻¹) / (w_M - w_M⁻¹))) = q ^ (4 * M) ∧
      C * q⁻¹ ^ 2 * q ^ P * (q * (((-w_M) * q - (-w_M)⁻¹ * q⁻¹) / ((-w_M) - (-w_M)⁻¹))) =
        q ^ (4 * M) := by
  have hden2 : q ^ (4 * M + 2) - C * q ^ (P + 2) ≠ 0 := sub_ne_zero.mpr hreg_den
  have hnum2 : q ^ (4 * M + 2) - C * q ^ P ≠ 0 := sub_ne_zero.mpr hreg_num
  let rhs : ℂ := (q ^ (4 * M + 2) - C * q ^ P) / (q ^ (4 * M + 2) - C * q ^ (P + 2))
  have hrhs0 : rhs ≠ 0 := div_ne_zero hnum2 hden2
  let w_M : ℂ := Complex.exp (Complex.log rhs / 2)
  have hwSq : w_M ^ 2 = rhs := by
    dsimp [w_M]
    rw [← Complex.exp_nat_mul]
    have h2 : (2 : ℕ) * (Complex.log rhs / 2) = Complex.log rhs := by
      push_cast
      ring
    rw [h2, Complex.exp_log hrhs0]
  have hw0 : w_M ≠ 0 := Complex.exp_ne_zero _
  have hwSq_ne_one : w_M ^ 2 ≠ 1 := by
    rw [hwSq]
    intro heq
    have h1 : q ^ (4 * M + 2) - C * q ^ P = q ^ (4 * M + 2) - C * q ^ (P + 2) :=
      (div_eq_one_iff_eq hden2).mp heq
    rw [pow_add q P 2] at h1
    have h2 : C * q ^ P * (q ^ 2 - 1) = 0 := by linear_combination h1
    have hCP : C * q ^ P ≠ 0 := mul_ne_zero hC (pow_ne_zero P hq)
    exact sub_ne_zero.mpr hq2 ((mul_eq_zero.mp h2).resolve_left hCP)
  have hden1 : w_M - w_M⁻¹ ≠ 0 := by
    intro h0
    apply hwSq_ne_one
    have hmul : w_M * (w_M - w_M⁻¹) = w_M ^ 2 - 1 := by field_simp
    rw [h0, mul_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  have hden1_neg : (-w_M) - (-w_M)⁻¹ ≠ 0 := by
    have : (-w_M) - (-w_M)⁻¹ = -(w_M - w_M⁻¹) := by
      rw [inv_neg]
      ring
    rw [this]
    exact neg_ne_zero.mpr hden1
  have heq1 : C * q⁻¹ ^ 2 * q ^ P * (q * ((w_M * q - w_M⁻¹ * q⁻¹) / (w_M - w_M⁻¹))) = q ^ (4 * M) :=
    (single_divergence_wSq_eq_general C q w_M M P hq hw0 hden1 hden2).mpr hwSq
  have heq2 :
      C * q⁻¹ ^ 2 * q ^ P * (q * (((-w_M) * q - (-w_M)⁻¹ * q⁻¹) / ((-w_M) - (-w_M)⁻¹))) =
        q ^ (4 * M) :=
    (single_divergence_wSq_eq_general C q (-w_M) M P hq (neg_ne_zero.mpr hw0)
      hden1_neg hden2).mpr (by simpa using hwSq)
  have hnum_w : w_M * q - w_M⁻¹ * q⁻¹ ≠ 0 := by
    intro h0
    rw [h0, zero_div, mul_zero, mul_zero] at heq1
    exact pow_ne_zero (4 * M) hq heq1.symm
  exact ⟨hden2, w_M, hw0, neg_ne_zero.mpr hw0, hden1, hden1_neg, hnum_w, hwSq,
    by simpa using hwSq, heq1, heq2⟩

/-- Non-singularity theorem on the generic parameter locus ($b(\eta) \neq 0$,
$q^{4M + 2} \notin \{e^{2\xi_+ + 2\xi_-} q^{2N + 2},\, e^{2\xi_+ + 2\xi_-} q^{2N}\}$),
producing two opposite nonzero roots $\pm w_M$ satisfying `w_M - w_M⁻¹ ≠ 0` and
`w_M * q - w_M⁻¹ * q⁻¹ ≠ 0`. -/
theorem single_divergence_nonsingular (η ξ_plus ξ_minus q : ℂ) (hq : q = Complex.exp η)
    (hη : b η ≠ 0) (N M : ℕ)
    (hreg_den : q ^ (4 * M + 2) ≠ Complex.exp (2 * ξ_plus + 2 * ξ_minus) * q ^ (2 * N + 2))
    (hreg_num : q ^ (4 * M + 2) ≠ Complex.exp (2 * ξ_plus + 2 * ξ_minus) * q ^ (2 * N)) :
    q ^ (4 * M + 2) - Complex.exp (2 * ξ_plus + 2 * ξ_minus) * q ^ (2 * N + 2) ≠ 0 ∧
    ∃ w_M : ℂ, w_M ≠ 0 ∧ -w_M ≠ 0 ∧
      w_M - w_M⁻¹ ≠ 0 ∧ (-w_M) - (-w_M)⁻¹ ≠ 0 ∧
      w_M * q - w_M⁻¹ * q⁻¹ ≠ 0 ∧
      w_M ^ 2 =
        (q ^ (4 * M + 2) - Complex.exp (2 * ξ_plus + 2 * ξ_minus) * q ^ (2 * N)) /
          (q ^ (4 * M + 2) - Complex.exp (2 * ξ_plus + 2 * ξ_minus) * q ^ (2 * N + 2)) ∧
      Complex.exp (2 * ξ_plus + 2 * ξ_minus) * q⁻¹ ^ 2 * q ^ (2 * N) *
          (q * ((w_M * q - w_M⁻¹ * q⁻¹) / (w_M - w_M⁻¹))) = q ^ (4 * M) ∧
      Complex.exp (2 * ξ_plus + 2 * ξ_minus) * q⁻¹ ^ 2 * q ^ (2 * N) *
          (q * (((-w_M) * q - (-w_M)⁻¹ * q⁻¹) / ((-w_M) - (-w_M)⁻¹))) = q ^ (4 * M) := by
  have hq0 : q ≠ 0 := hq ▸ Complex.exp_ne_zero η
  have hq2 : q ^ 2 ≠ 1 := by
    intro hsq
    apply hη
    rw [b_eq_exp_sub, ← hq, Complex.exp_neg, ← hq]
    have hinv : q⁻¹ = q := by
      apply mul_right_cancel₀ hq0
      rw [inv_mul_cancel₀ hq0, ← sq, hsq]
    rw [hinv, sub_self, zero_div]
  rcases single_divergence_nonsingular_general (Complex.exp (2 * ξ_plus + 2 * ξ_minus)) q
    M (2 * N) hq0 (Complex.exp_ne_zero _) hq2 hreg_den hreg_num with
    ⟨hden, w_M, hw0, hneg0, hd1, hd2, hnum, hwSq, _, heq1, heq2⟩
  exact ⟨hden, w_M, hw0, hneg0, hd1, hd2, hnum, hwSq, heq1, heq2⟩

/-! ### Proposition 3.1 Part 3: Multiple Diverging Rapidities -/

/-- **Proposition 3.1, Part 3 (`ReflectingBC12.tex:301, 331-340`)**:
When $J + 1$ rapidities diverge as $v_{\mathrm{div}, k} = t_N + c_k$
($e^{v_{\mathrm{div}, k} - t_N} = w_k = e^{c_k}$) while the remaining $M$ rapidities
$v_0, \dots, v_{M-1}$ stay finite as $\mathrm{Re}(t_N) \to +\infty$:
1. The $M$ finite rapidities decouple from $\{w_k\}$ and converge to the $M$-rapidity exact Bethe
   equations on the $N$-site chain `t` (with $t_N$ removed).
2. Each diverging rapidity $k \in \{0, \dots, J\}$ satisfies the coupled $(J+1)$-variable
   asymptotic equation for `exactBetheLHS`. -/
theorem bethe_limit_multi_divergence (η ξ_plus ξ_minus q : ℂ) (hq : q = Complex.exp η)
    {N M J : ℕ} (t : Fin N → ℂ) (v : Fin M → ℂ)
    (c w : Fin (J + 1) → ℂ) (hw : ∀ k : Fin (J + 1), w k = Complex.exp (c k)) :
    (∀ m : Fin M,
      Tendsto (fun t_N : ℂ ↦
          exactBetheLHS η ξ_plus ξ_minus (Fin.snoc t t_N)
            (Fin.append v (fun k ↦ t_N + c k)) (Fin.castAdd (J + 1) m))
        (comap Complex.re atTop) (𝓝 (exactBetheLHS η ξ_plus ξ_minus t v m)) ∧
      Tendsto (fun t_N : ℂ ↦
          betheRHS η (Fin.append v (fun k ↦ t_N + c k)) (Fin.castAdd (J + 1) m))
        (comap Complex.re atTop) (𝓝 (betheRHS η v m))) ∧
    (∀ k : Fin (J + 1),
      Tendsto (fun t_N : ℂ ↦
          exactBetheLHS η ξ_plus ξ_minus (Fin.snoc t t_N)
            (Fin.append v (fun j ↦ t_N + c j)) (Fin.natAdd M k))
        (comap Complex.re atTop)
        (𝓝 (Complex.exp (2 * ξ_plus + 2 * ξ_minus) * q⁻¹ ^ 2 * q ^ (2 * N) *
          (q * ((w k * q - (w k)⁻¹ * q⁻¹) / (w k - (w k)⁻¹))))) ∧
      Tendsto (fun t_N : ℂ ↦
          betheRHS η (Fin.append v (fun j ↦ t_N + c j)) (Fin.natAdd M k))
        (comap Complex.re atTop)
        (𝓝 (q ^ (4 * M) * q ^ (2 * J) *
          ∏ j ∈ Finset.univ.erase k,
            ((w k * (w j)⁻¹ * q - (w k)⁻¹ * w j * q⁻¹) /
              (w k * (w j)⁻¹ * q⁻¹ - (w k)⁻¹ * w j * q))))) := by
  refine ⟨fun m ↦ ⟨?_, ?_⟩, fun k ↦ ⟨?_, ?_⟩⟩
  · have heq : (fun t_N : ℂ ↦
        exactBetheLHS η ξ_plus ξ_minus (Fin.snoc t t_N)
          (Fin.append v (fun k ↦ t_N + c k)) (Fin.castAdd (J + 1) m)) =
        fun t_N : ℂ ↦ exactBetheLHS η ξ_plus ξ_minus (Fin.snoc t t_N) v m := by
      ext t_N
      simp only [exactBetheLHS_def, Fin.append_left]
    rw [heq]
    exact exactBetheLHS_all_finite_tendsto η ξ_plus ξ_minus t v m
  · have heq : (fun t_N : ℂ ↦
        betheRHS η (Fin.append v (fun j ↦ t_N + c j)) (Fin.castAdd (J + 1) m)) =
        fun t_N : ℂ ↦
          betheRHS η v m * ∏ j : Fin (J + 1), rapidityFactor η (v m) (t_N + c j) := by
      ext t_N
      simp only [betheRHS_def, Fin.append_left]
      rw [prod_erase_castAdd]
      simp only [Fin.append_left, Fin.append_right]
    rw [heq]
    have hprod := tendsto_prod Finset.univ (fun j t_N ↦ rapidityFactor η (v m) (t_N + c j))
      (fun _ ↦ (1 : ℂ)) fun j _ ↦
        rapidityFactor_tendsto_one_of_right_diverging η (v m) (c j)
    have hconst : (∏ _j : Fin (J + 1), (1 : ℂ)) = 1 := Finset.prod_const_one
    rw [hconst] at hprod
    have hmul := (tendsto_const_nhds (x := betheRHS η v m)).mul hprod
    rwa [mul_one] at hmul
  · have heq : (fun t_N : ℂ ↦
        exactBetheLHS η ξ_plus ξ_minus (Fin.snoc t t_N)
          (Fin.append v (fun j ↦ t_N + c j)) (Fin.natAdd M k)) =
        fun t_N : ℂ ↦
          boundaryFactor η ξ_plus ξ_minus (t_N + c k) *
            (∏ i : Fin N, exactSiteFactor η (t_N + c k) (t i)) *
            exactSiteFactor η (t_N + c k) t_N := by
      ext t_N
      simp only [exactBetheLHS_def, Fin.append_right, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last]
      ring
    rw [heq]
    have hb := boundaryFactor_tendsto η ξ_plus ξ_minus (c k)
    have hsites : Tendsto (fun t_N : ℂ ↦ ∏ i : Fin N, exactSiteFactor η (t_N + c k) (t i))
        (comap Complex.re atTop) (𝓝 (q ^ (2 * N))) := by
      have hp := tendsto_prod Finset.univ (fun i t_N ↦ exactSiteFactor η (t_N + c k) (t i))
        (fun _ ↦ Complex.exp η ^ 2) fun i _ ↦
          exactSiteFactor_tendsto_pow2_of_diverging_v η (c k) (t i)
      have hconst : (∏ _i : Fin N, Complex.exp η ^ 2) = q ^ (2 * N) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm, hq]
      rwa [hconst] at hp
    have hdiag := exactSiteFactor_diag_tendsto η (c k) (w k) q (hw k) hq
    have hlim : Complex.exp (2 * ξ_plus + 2 * ξ_minus) * q⁻¹ ^ 2 * q ^ (2 * N) *
        (q * ((w k * q - (w k)⁻¹ * q⁻¹) / (w k - (w k)⁻¹))) =
        Complex.exp (2 * ξ_plus + 2 * ξ_minus) * (Complex.exp η)⁻¹ ^ 2 * q ^ (2 * N) *
          (q * ((w k * q - (w k)⁻¹ * q⁻¹) / (w k - (w k)⁻¹))) := by
      rw [← hq]
    rw [hlim]
    exact (hb.mul hsites).mul hdiag
  · have heq : (fun t_N : ℂ ↦
        betheRHS η (Fin.append v (fun j ↦ t_N + c j)) (Fin.natAdd M k)) =
        fun t_N : ℂ ↦
          (∏ i : Fin M, rapidityFactor η (t_N + c k) (v i)) *
            (∏ j ∈ Finset.univ.erase k, rapidityFactor η (t_N + c k) (t_N + c j)) := by
      ext t_N
      simp only [betheRHS_def, Fin.append_right]
      rw [prod_erase_natAdd]
      simp only [Fin.append_left, Fin.append_right]
    rw [heq]
    have hfin : Tendsto (fun t_N : ℂ ↦ ∏ i : Fin M, rapidityFactor η (t_N + c k) (v i))
        (comap Complex.re atTop) (𝓝 (q ^ (4 * M))) := by
      have hp := tendsto_prod Finset.univ (fun i t_N ↦ rapidityFactor η (t_N + c k) (v i))
        (fun _ ↦ Complex.exp η ^ 4) fun i _ ↦
          rapidityFactor_tendsto_pow4_of_left_diverging η (c k) (v i)
      have hconst : (∏ _i : Fin M, Complex.exp η ^ 4) = q ^ (4 * M) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm, hq]
      rwa [hconst] at hp
    have hdiv : Tendsto (fun t_N : ℂ ↦
        ∏ j ∈ Finset.univ.erase k, rapidityFactor η (t_N + c k) (t_N + c j))
        (comap Complex.re atTop)
        (𝓝 (q ^ (2 * J) *
          ∏ j ∈ Finset.univ.erase k,
            ((w k * (w j)⁻¹ * q - (w k)⁻¹ * w j * q⁻¹) /
              (w k * (w j)⁻¹ * q⁻¹ - (w k)⁻¹ * w j * q)))) := by
      have hp := tendsto_prod (Finset.univ.erase k)
        (fun j t_N ↦ rapidityFactor η (t_N + c k) (t_N + c j))
        (fun j ↦ q ^ 2 * ((w k * (w j)⁻¹ * q - (w k)⁻¹ * w j * q⁻¹) /
          (w k * (w j)⁻¹ * q⁻¹ - (w k)⁻¹ * w j * q)))
        fun j _ ↦
          rapidityFactor_both_diverging_tendsto η (c k) (c j) (w k) (w j) q (hw k) (hw j) hq
      have hcard : (Finset.univ.erase k : Finset (Fin (J + 1))).card = J := by
        simp [Finset.card_erase_of_mem]
      have hprod_split :
          (∏ j ∈ Finset.univ.erase k,
            (q ^ 2 * ((w k * (w j)⁻¹ * q - (w k)⁻¹ * w j * q⁻¹) /
              (w k * (w j)⁻¹ * q⁻¹ - (w k)⁻¹ * w j * q)))) =
          q ^ (2 * J) *
            ∏ j ∈ Finset.univ.erase k,
              ((w k * (w j)⁻¹ * q - (w k)⁻¹ * w j * q⁻¹) /
                (w k * (w j)⁻¹ * q⁻¹ - (w k)⁻¹ * w j * q)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, ← pow_mul]
      rwa [hprod_split] at hp
    have hmul := hfin.mul hdiv
    rwa [← mul_assoc] at hmul

end Papers.arxiv_1709_07416
