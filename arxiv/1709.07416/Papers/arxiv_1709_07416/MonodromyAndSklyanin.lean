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

public import Papers.arxiv_1709_07416.SingleRowAndReflection
import Mathlib.Topology.Instances.Matrix

/-!
# Sklyanin Algebra Commutation Relations, Pseudovacuum Actions, and Transfer Matrix

Derives the Sklyanin algebra commutation relations (`doubleB_comm`, `doubleA_mul_doubleB`,
`doubleD_mul_doubleB`, `doubleDTilde_mul_doubleB`) from the operator reflection equation, proves
the pseudovacuum actions on $\Omega = e_-^{\otimes N}$ and $\Omega_+ = e_+^{\otimes N}$
(`doubleA_omegaPlusVec`, `doubleDTilde_omegaPlusVec`), and defines the double-row transfer matrix
`transferMatrix` together with its $\tilde{\mathcal{D}}$ decomposition
(`transferMatrix_eq_doubleDTilde`, `ReflectingBC12.tex`, Sections 2.1–2.2).
-/

public section

namespace Papers.arxiv_1709_07416

open Matrix Filter Topology
open scoped BigOperators

/-! ### Continuity and Real-Shift Extension Helpers -/

private lemma re_eq_zero_of_b_eq_zero {w : ℂ} (h : b w = 0) : w.re = 0 := by
  have heq : Complex.exp w = Complex.exp (-w) := sub_eq_zero.mp (by simpa [b_eq_exp_sub] using h)
  have hnorm : Real.exp w.re = Real.exp (-w.re) := by
    simpa [Complex.norm_exp] using congrArg norm heq
  linarith [Real.exp_injective hnorm]

private lemma eventually_b_add_mul_real_ne_zero (z : ℂ) {c : ℝ} (hc : c ≠ 0) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ, b (z + ((c * ε : ℝ) : ℂ)) ≠ 0 := by
  have hne : ∀ᶠ ε : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ, z.re + c * ε ≠ 0 := by
    by_cases hz : z.re = 0
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simp [hz, hc, Set.mem_compl_singleton_iff.mp hε]
    · have hcont : ContinuousAt (fun ε : ℝ ↦ z.re + c * ε) 0 := by fun_prop
      exact nhdsWithin_le_nhds (hcont.eventually_ne (by simpa using hz))
  filter_upwards [hne] with ε hε hb0
  have hre := re_eq_zero_of_b_eq_zero hb0
  simp only [Complex.add_re, Complex.ofReal_re] at hre
  exact hε hre

private lemma eq_of_eventually_realShift {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : ℝ → E} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (heq : ∀ᶠ ε : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ, f ε = g ε) : f 0 = g 0 :=
  tendsto_nhds_unique ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' heq)
    (hg.tendsto.mono_left nhdsWithin_le_nhds)

private lemma continuous_b_aux : Continuous b := by
  simpa [funext b_def] using Complex.continuous_sinh

private lemma continuous_rMatrix_aux (η : ℂ) : Continuous (fun x : ℂ ↦ rMatrix η x) := by
  refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
  rcases p with ⟨a, c⟩; rcases q with ⟨a', c'⟩
  rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨c, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨a', rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨c', rfl⟩ with rfl | rfl <;>
    simp only [rMatrix_def, Matrix.of_apply, Prod.mk.injEq, Prod.swap_prod_mk,
      one_ne_zero, zero_ne_one, and_false, false_and, and_self, ↓reduceIte]
  all_goals first
    | exact continuous_const
    | exact continuous_b_aux
    | exact continuous_b_aux.comp (continuous_id.add continuous_const)

private lemma continuous_laxMatrix_aux (η s : ℂ) (N : ℕ) (i : Fin N) :
    Continuous (fun x : ℂ ↦ laxMatrix η x s N i) := by
  refine continuous_pi fun a ↦ continuous_pi fun c ↦
    continuous_pi fun σ ↦ continuous_pi fun σ' ↦ ?_
  simp only [laxMatrix_apply]
  split_ifs
  · exact (((continuous_apply (c, σ' i)).comp
      ((continuous_apply (a, σ i)).comp (continuous_rMatrix_aux η))).comp
      (continuous_sub_right s))
  · exact continuous_const

private lemma continuous_liftInitOpMatrix_aux {N : ℕ} :
    Continuous (fun M : Matrix (Fin 2) (Fin 2) (QuantumOp N) ↦ liftInitOpMatrix M) := by
  refine continuous_pi fun a ↦ continuous_pi fun c ↦
    continuous_pi fun σ ↦ continuous_pi fun σ' ↦ ?_
  simp only [liftInitOpMatrix_apply, liftInitOp_apply]
  split_ifs
  · exact (continuous_apply (Fin.init σ')).comp ((continuous_apply (Fin.init σ)).comp
      ((continuous_apply c).comp ((continuous_apply a).comp continuous_id)))
  · exact continuous_const

private lemma continuous_singleRowMonodromy_aux (η : ℂ) :
    {N : ℕ} → (t : Fin N → ℂ) → Continuous (fun x : ℂ ↦ singleRowMonodromy η x t)
  | 0, _ => continuous_const
  | N + 1, t => Continuous.mul (continuous_laxMatrix_aux η (t (Fin.last N)) (N + 1) (Fin.last N))
      (continuous_liftInitOpMatrix_aux.comp (continuous_singleRowMonodromy_aux η (Fin.init t)))

private lemma continuous_doubleRowMonodromy_aux (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    Continuous (fun x : ℂ ↦ doubleRowMonodromy η x ξ t) := by
  have hT1 := continuous_singleRowMonodromy_aux η t
  have hT2 := (continuous_singleRowMonodromy_aux η t).comp continuous_neg
  have haux : Continuous (fun x : ℂ ↦ auxTranspose (singleRowMonodromy η (-x) t)) :=
    continuous_pi fun a ↦ continuous_pi fun c ↦
      (continuous_apply a).comp ((continuous_apply c).comp hT2)
  have hk : Continuous (fun x : ℂ ↦
      (kMatrix ξ (x - η / 2)).map (algebraMap ℂ (QuantumOp N))) := by
    refine continuous_pi fun a ↦ continuous_pi fun c ↦ ?_
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨c, rfl⟩ with rfl | rfl <;>
      simp only [Matrix.map_apply, Algebra.algebraMap_eq_smul_one, kMatrix_apply_zero_zero,
        kMatrix_apply_zero_one, kMatrix_apply_one_zero, kMatrix_apply_one_one, zero_smul]
    · exact (continuous_b_aux.comp
        ((continuous_sub_right (η / 2)).add continuous_const)).smul continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact ((continuous_b_aux.comp
        ((continuous_sub_right (η / 2)).sub continuous_const)).neg).smul continuous_const
  exact Continuous.mul (Continuous.mul hT1 hk)
    (Continuous.mul (Continuous.mul continuous_const haux) continuous_const)

private lemma continuous_doubleA_aux (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    Continuous (fun x : ℂ ↦ doubleA η x ξ t) :=
  (continuous_apply 0).comp ((continuous_apply 0).comp (continuous_doubleRowMonodromy_aux η ξ t))

private lemma continuous_doubleB_aux (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    Continuous (fun x : ℂ ↦ doubleB η x ξ t) :=
  (continuous_apply 1).comp ((continuous_apply 0).comp (continuous_doubleRowMonodromy_aux η ξ t))

private lemma continuous_doubleD_aux (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    Continuous (fun x : ℂ ↦ doubleD η x ξ t) :=
  (continuous_apply 1).comp ((continuous_apply 1).comp (continuous_doubleRowMonodromy_aux η ξ t))

private lemma continuous_doubleDTilde_aux (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    Continuous (fun x : ℂ ↦ doubleDTilde η x ξ t) :=
  ((continuous_b_aux.comp (continuous_const.mul continuous_id)).smul
    (continuous_doubleD_aux η ξ t)).sub ((continuous_doubleA_aux η ξ t).const_smul (b η))

/-! ### Sklyanin Algebra Commutation Relations -/

private lemma sub_add_eta (a b η : ℂ) : (a + b - η) + η = a + b := by ring
private lemma refl_lhs_apply {N : ℕ} (η u v : ℂ) (U1 U2 : Matrix (Fin 2) (Fin 2) (QuantumOp N))
    (p q : Fin 2 × Fin 2) :
    (auxR12 N η (u - v) * aux1 U1 * auxR12 N η (u + v - η) * aux2 U2) p q =
      ∑ l : Fin 2, ∑ k : Fin 2, ∑ j : Fin 2, ∑ i : Fin 2,
        (rMatrix η (u - v) p (i, j) * rMatrix η (u + v - η) (k, j) (q.1, l)) •
          (U1 i k * U2 l q.2) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, auxR12_apply, aux1_apply, aux2_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_mul, Finset.mul_sum, ← Algebra.smul_def, ← Algebra.commutes, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

private lemma refl_rhs_apply {N : ℕ} (η u v : ℂ) (U1 U2 : Matrix (Fin 2) (Fin 2) (QuantumOp N))
    (p q : Fin 2 × Fin 2) :
    (aux2 U2 * auxR12 N η (u + v - η) * aux1 U1 * auxR12 N η (u - v)) p q =
      ∑ l : Fin 2, ∑ k : Fin 2, ∑ j : Fin 2, ∑ i : Fin 2,
        (rMatrix η (u + v - η) (p.1, i) (j, k) * rMatrix η (u - v) (l, k) q) •
          (U2 p.2 i * U1 j l) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, auxR12_apply, aux1_apply, aux2_apply,
    mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_mul, Finset.mul_sum, ← Algebra.smul_def, ← Algebra.commutes, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]

private lemma refl_entry_formula (η ξ u v : ℂ) {N : ℕ} (t : Fin N → ℂ) (p q : Fin 2 × Fin 2) :
    (∑ l : Fin 2, ∑ k : Fin 2, ∑ j : Fin 2, ∑ i : Fin 2,
      (rMatrix η (u - v) p (i, j) * rMatrix η (u + v - η) (k, j) (q.1, l)) •
        (doubleRowMonodromy η u ξ t i k * doubleRowMonodromy η v ξ t l q.2)) =
    ∑ l : Fin 2, ∑ k : Fin 2, ∑ j : Fin 2, ∑ i : Fin 2,
      (rMatrix η (u + v - η) (p.1, i) (j, k) * rMatrix η (u - v) (l, k) q) •
        (doubleRowMonodromy η v ξ t p.2 i * doubleRowMonodromy η u ξ t j l) := by
  have h := congrFun (congrFun (doubleRowMonodromy_reflection_eq η ξ u v t) p) q
  rwa [refl_lhs_apply, refl_rhs_apply] at h

private lemma refl_entry_00 (η ξ u v : ℂ) {N : ℕ} (t : Fin N → ℂ) (q : Fin 2 × Fin 2) :
    (b (u - v + η) * rMatrix η (u + v - η) (0, 0) (q.1, 0)) •
        (doubleA η u ξ t * doubleRowMonodromy η v ξ t 0 q.2) +
      (b (u - v + η) * rMatrix η (u + v - η) (1, 0) (q.1, 0)) •
        (doubleB η u ξ t * doubleRowMonodromy η v ξ t 0 q.2) +
      (b (u - v + η) * rMatrix η (u + v - η) (1, 0) (q.1, 1)) •
        (doubleB η u ξ t * doubleRowMonodromy η v ξ t 1 q.2) =
    (b (u + v) * rMatrix η (u - v) (0, 0) q) • (doubleA η v ξ t * doubleA η u ξ t) +
      (b η * rMatrix η (u - v) (0, 0) q) • (doubleB η v ξ t * doubleRowMonodromy η u ξ t 1 0) +
      (b (u + v - η) * rMatrix η (u - v) (0, 1) q) • (doubleB η v ξ t * doubleA η u ξ t) +
      ((b (u + v) * rMatrix η (u - v) (1, 0) q) • (doubleA η v ξ t * doubleB η u ξ t) +
        (b η * rMatrix η (u - v) (1, 0) q) • (doubleB η v ξ t * doubleD η u ξ t) +
        (b (u + v - η) * rMatrix η (u - v) (1, 1) q) • (doubleB η v ξ t * doubleB η u ξ t)) := by
  have h := refl_entry_formula η ξ u v t (0, 0) q
  simp only [Fin.sum_univ_two, rMatrix_def, Matrix.of_apply, Prod.mk.injEq, Prod.swap_prod_mk,
    one_ne_zero, zero_ne_one, and_self, true_and, false_and, and_false, ↓reduceIte, zero_mul,
    mul_zero, zero_smul, zero_add, add_zero, sub_add_eta, ← doubleA_def, ← doubleB_def,
    ← doubleD_def] at h
  simpa only [rMatrix_def, Matrix.of_apply, Prod.mk.injEq, Prod.swap_prod_mk, one_ne_zero,
    zero_ne_one, and_self, true_and, false_and, and_false, ↓reduceIte, sub_add_eta] using h

private lemma refl_entry_00_01 (η ξ u v : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    (b (u - v + η) * b (u + v)) • (doubleA η u ξ t * doubleB η v ξ t) +
        (b (u - v + η) * b η) • (doubleB η u ξ t * doubleD η v ξ t) =
      (b (u - v) * b (u + v - η)) • (doubleB η v ξ t * doubleA η u ξ t) +
        (b η * b (u + v)) • (doubleA η v ξ t * doubleB η u ξ t) +
        (b η ^ 2) • (doubleB η v ξ t * doubleD η u ξ t) := by
  have h := refl_entry_00 η ξ u v t (0, 1)
  simp only [rMatrix_def, Matrix.of_apply, Prod.mk.injEq, Prod.swap_prod_mk, one_ne_zero,
    zero_ne_one, and_self, false_and, and_false, ↓reduceIte, mul_zero, zero_smul, zero_add,
    add_zero, sub_add_eta, ← doubleB_def, ← doubleD_def] at h
  rw [← sub_eq_zero, ← sub_eq_zero.mpr h]; module

private lemma refl_entry_00_10 (η ξ u v : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    (b (u - v + η) * b (u + v - η)) • (doubleB η u ξ t * doubleA η v ξ t) =
      (b η * b (u + v - η)) • (doubleB η v ξ t * doubleA η u ξ t) +
        (b (u - v) * b (u + v)) • (doubleA η v ξ t * doubleB η u ξ t) +
        (b (u - v) * b η) • (doubleB η v ξ t * doubleD η u ξ t) := by
  have h := refl_entry_00 η ξ u v t (1, 0)
  simp only [rMatrix_def, Matrix.of_apply, Prod.mk.injEq, Prod.swap_prod_mk, one_ne_zero,
    zero_ne_one, and_self, false_and, and_false, ↓reduceIte, mul_zero, zero_smul, zero_add,
    add_zero, ← doubleA_def] at h
  rw [← sub_eq_zero, ← sub_eq_zero.mpr h]; module

private lemma refl_entry_01_11 (η ξ u v : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    (b (u - v) * b η) • (doubleA η u ξ t * doubleB η v ξ t) +
        (b η * b (u + v - η)) • (doubleD η u ξ t * doubleB η v ξ t) +
        (b (u - v) * b (u + v)) • (doubleB η u ξ t * doubleD η v ξ t) =
      (b (u - v + η) * b (u + v - η)) • (doubleD η v ξ t * doubleB η u ξ t) := by
  have h := refl_entry_formula η ξ u v t (0, 1) (1, 1)
  simp only [Fin.sum_univ_two, rMatrix_def, Matrix.of_apply, Prod.mk.injEq, Prod.swap_prod_mk,
    one_ne_zero, zero_ne_one, and_self, true_and, false_and, and_false, ↓reduceIte, zero_mul,
    mul_zero, zero_smul, zero_add, add_zero, sub_add_eta, ← doubleA_def, ← doubleB_def,
    ← doubleD_def] at h
  rw [← sub_eq_zero, ← sub_eq_zero.mpr h]; module

private lemma refl_entry_00_11 (η ξ u v : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    (b (u - v + η) * b (u + v - η)) • (doubleB η u ξ t * doubleB η v ξ t) =
      (b (u - v + η) * b (u + v - η)) • (doubleB η v ξ t * doubleB η u ξ t) := by
  have h := refl_entry_00 η ξ u v t (1, 1)
  simp only [rMatrix_def, Matrix.of_apply, Prod.mk.injEq, Prod.swap_prod_mk, one_ne_zero,
    zero_ne_one, and_self, false_and, and_false, ↓reduceIte, mul_zero, zero_smul, zero_add,
    add_zero, ← doubleB_def] at h
  simpa only [mul_comm (b (u + v - η))] using h

private lemma doubleB_comm_of_ne_aux (η ξ u v : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (h1 : b (u - v + η) ≠ 0) (h2 : b (u + v - η) ≠ 0) :
    doubleB η u ξ t * doubleB η v ξ t = doubleB η v ξ t * doubleB η u ξ t :=
  smul_right_injective (QuantumOp N) (mul_ne_zero h1 h2) (refl_entry_00_11 η ξ u v t)

/-- Commutativity $[\mathcal{B}(u), \mathcal{B}(v)] = 0$ of the double-row creation operators
for all spectral parameters $u, v \in \mathbb{C}$ (`ReflectingBC12.tex`, Section 2.2). -/
theorem doubleB_comm (η ξ u v : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleB η u ξ t * doubleB η v ξ t = doubleB η v ξ t * doubleB η u ξ t := by
  have hshift : Continuous (fun ε : ℝ ↦ u + (ε : ℂ)) :=
    continuous_const.add Complex.continuous_ofReal
  have hL : Continuous (fun ε : ℝ ↦ doubleB η (u + (ε : ℂ)) ξ t * doubleB η v ξ t) :=
    ((continuous_doubleB_aux η ξ t).comp hshift).mul continuous_const
  have hR : Continuous (fun ε : ℝ ↦ doubleB η v ξ t * doubleB η (u + (ε : ℂ)) ξ t) :=
    continuous_const.mul ((continuous_doubleB_aux η ξ t).comp hshift)
  have heq : ∀ᶠ ε : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
      doubleB η (u + (ε : ℂ)) ξ t * doubleB η v ξ t =
        doubleB η v ξ t * doubleB η (u + (ε : ℂ)) ξ t := by
    filter_upwards [eventually_b_add_mul_real_ne_zero (u - v + η) one_ne_zero,
      eventually_b_add_mul_real_ne_zero (u + v - η) one_ne_zero] with ε h1 h2
    refine doubleB_comm_of_ne_aux η ξ (u + (ε : ℂ)) v t ?_ ?_
    · simpa [show u + (ε : ℂ) - v + η = (u - v + η) + ((1 * ε : ℝ) : ℂ) by push_cast; ring] using h1
    · simpa [show u + (ε : ℂ) + v - η = (u + v - η) + ((1 * ε : ℝ) : ℂ) by push_cast; ring] using h2
  simpa using eq_of_eventually_realShift hL.continuousAt hR.continuousAt heq

private lemma doubleA_mul_doubleB_of_ne_aux (η ξ u v : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (h1 : b (u - v) ≠ 0) (h2 : b (u + v) ≠ 0) (h3 : b (u - v + η) ≠ 0) :
    doubleA η u ξ t * doubleB η v ξ t =
      (b (u - v - η) * b (u + v - η) / (b (u - v) * b (u + v))) •
          (doubleB η v ξ t * doubleA η u ξ t) +
        (b η * b (u + v - η) / (b (u - v) * b (u + v))) •
          (doubleB η u ξ t * doubleA η v ξ t) -
        (b η / b (u + v)) • (doubleB η u ξ t * doubleD η v ξ t) := by
  have hdiff : b (u - v) ^ 2 - b η ^ 2 = b (u - v + η) * b (u - v - η) :=
    (b_add_mul_b_sub (u - v) η).symm
  refine Matrix.ext fun σ σ' ↦ ?_
  have e1 := congrFun (congrFun (refl_entry_00_01 η ξ u v t) σ) σ'
  have e2 := congrFun (congrFun (refl_entry_00_10 η ξ u v t) σ) σ'
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 ⊢
  have hpoly : b (u - v + η) * (b (u - v) * b (u + v) * (doubleA η u ξ t * doubleB η v ξ t) σ σ') =
      b (u - v + η) * (b (u - v - η) * b (u + v - η) * (doubleB η v ξ t * doubleA η u ξ t) σ σ' +
        b η * b (u + v - η) * (doubleB η u ξ t * doubleA η v ξ t) σ σ' -
        b η * b (u - v) * (doubleB η u ξ t * doubleD η v ξ t) σ σ') := by
    linear_combination b (u - v) * e1 - b η * e2 +
      (b (u + v - η) * (doubleB η v ξ t * doubleA η u ξ t) σ σ') * hdiff
  rw [show (doubleA η u ξ t * doubleB η v ξ t) σ σ' =
    (b (u - v) * b (u + v) * (doubleA η u ξ t * doubleB η v ξ t) σ σ') / (b (u - v) * b (u + v))
    by field_simp [h1, h2], mul_left_cancel₀ h3 hpoly]; field_simp [h1, h2]

/-- First Sklyanin commutation relation for $\mathcal{A}(u) \mathcal{B}(v)$ (`ReflectingBC12.tex`,
Section 2.2), requiring only the genuine denominator conditions $b(u - v) \neq 0$ and
$b(u + v) \neq 0$. -/
theorem doubleA_mul_doubleB (η ξ u v : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (h1 : b (u - v) ≠ 0) (h2 : b (u + v) ≠ 0) :
    doubleA η u ξ t * doubleB η v ξ t =
      (b (u - v - η) * b (u + v - η) / (b (u - v) * b (u + v))) •
          (doubleB η v ξ t * doubleA η u ξ t) +
        (b η * b (u + v - η) / (b (u - v) * b (u + v))) •
          (doubleB η u ξ t * doubleA η v ξ t) -
        (b η / b (u + v)) • (doubleB η u ξ t * doubleD η v ξ t) := by
  have hsh : Continuous (fun ε : ℝ ↦ u + (ε : ℂ)) := continuous_const.add Complex.continuous_ofReal
  have hb_sub : ContinuousAt (fun ε : ℝ ↦ b (u + (ε : ℂ) - v)) 0 :=
    (continuous_b_aux.comp (hsh.sub continuous_const)).continuousAt
  have hb_add : ContinuousAt (fun ε : ℝ ↦ b (u + (ε : ℂ) + v)) 0 :=
    (continuous_b_aux.comp (hsh.add continuous_const)).continuousAt
  have hden0 : b (u + ((0 : ℝ) : ℂ) - v) * b (u + ((0 : ℝ) : ℂ) + v) ≠ 0 := by
    simpa using mul_ne_zero h1 h2
  have hL : ContinuousAt (fun ε : ℝ ↦ doubleA η (u + (ε : ℂ)) ξ t * doubleB η v ξ t) 0 :=
    (((continuous_doubleA_aux η ξ t).comp hsh).mul continuous_const).continuousAt
  have hR : ContinuousAt (fun ε : ℝ ↦
      (b (u + (ε : ℂ) - v - η) * b (u + (ε : ℂ) + v - η) /
          (b (u + (ε : ℂ) - v) * b (u + (ε : ℂ) + v))) •
          (doubleB η v ξ t * doubleA η (u + (ε : ℂ)) ξ t) +
        (b η * b (u + (ε : ℂ) + v - η) / (b (u + (ε : ℂ) - v) * b (u + (ε : ℂ) + v))) •
          (doubleB η (u + (ε : ℂ)) ξ t * doubleA η v ξ t) -
        (b η / b (u + (ε : ℂ) + v)) • (doubleB η (u + (ε : ℂ)) ξ t * doubleD η v ξ t)) 0 := by
    have hc1 : ContinuousAt (fun ε : ℝ ↦ b (u + (ε : ℂ) - v - η) * b (u + (ε : ℂ) + v - η) /
        (b (u + (ε : ℂ) - v) * b (u + (ε : ℂ) + v))) 0 :=
      (((continuous_b_aux.comp ((hsh.sub continuous_const).sub continuous_const)).mul
        (continuous_b_aux.comp ((hsh.add continuous_const).sub continuous_const))).continuousAt).div
        (hb_sub.mul hb_add) hden0
    have hc2 : ContinuousAt (fun ε : ℝ ↦ b η * b (u + (ε : ℂ) + v - η) /
        (b (u + (ε : ℂ) - v) * b (u + (ε : ℂ) + v))) 0 :=
      ((continuous_const.mul
        (continuous_b_aux.comp ((hsh.add continuous_const).sub continuous_const))).continuousAt).div
        (hb_sub.mul hb_add) hden0
    have hc3 : ContinuousAt (fun ε : ℝ ↦ b η / b (u + (ε : ℂ) + v)) 0 :=
      continuousAt_const.div hb_add (by simpa using h2)
    have hBA : ContinuousAt (fun ε : ℝ ↦ doubleB η v ξ t * doubleA η (u + (ε : ℂ)) ξ t) 0 :=
      (continuous_const.mul ((continuous_doubleA_aux η ξ t).comp hsh)).continuousAt
    have hBA' : ContinuousAt (fun ε : ℝ ↦ doubleB η (u + (ε : ℂ)) ξ t * doubleA η v ξ t) 0 :=
      (((continuous_doubleB_aux η ξ t).comp hsh).mul continuous_const).continuousAt
    have hBD' : ContinuousAt (fun ε : ℝ ↦ doubleB η (u + (ε : ℂ)) ξ t * doubleD η v ξ t) 0 :=
      (((continuous_doubleB_aux η ξ t).comp hsh).mul continuous_const).continuousAt
    exact ((hc1.smul hBA).add (hc2.smul hBA')).sub (hc3.smul hBD')
  have heq : ∀ᶠ ε : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
      doubleA η (u + (ε : ℂ)) ξ t * doubleB η v ξ t =
        (b (u + (ε : ℂ) - v - η) * b (u + (ε : ℂ) + v - η) /
            (b (u + (ε : ℂ) - v) * b (u + (ε : ℂ) + v))) •
            (doubleB η v ξ t * doubleA η (u + (ε : ℂ)) ξ t) +
          (b η * b (u + (ε : ℂ) + v - η) / (b (u + (ε : ℂ) - v) * b (u + (ε : ℂ) + v))) •
            (doubleB η (u + (ε : ℂ)) ξ t * doubleA η v ξ t) -
          (b η / b (u + (ε : ℂ) + v)) • (doubleB η (u + (ε : ℂ)) ξ t * doubleD η v ξ t) := by
    filter_upwards [eventually_b_add_mul_real_ne_zero (u - v) one_ne_zero,
      eventually_b_add_mul_real_ne_zero (u + v) one_ne_zero,
      eventually_b_add_mul_real_ne_zero (u - v + η) one_ne_zero] with ε he1 he2 he3
    refine doubleA_mul_doubleB_of_ne_aux η ξ (u + (ε : ℂ)) v t ?_ ?_ ?_
    · simpa [show u + (ε : ℂ) - v = (u - v) + ((1 * ε : ℝ) : ℂ) by push_cast; ring] using he1
    · simpa [show u + (ε : ℂ) + v = (u + v) + ((1 * ε : ℝ) : ℂ) by push_cast; ring] using he2
    · simpa [show u + (ε : ℂ) - v + η = (u - v + η) + ((1 * ε : ℝ) : ℂ) by push_cast; ring]
        using he3
  simpa using eq_of_eventually_realShift hL hR heq

private lemma exp_two_mul (z : ℂ) : Complex.exp (2 * z) = Complex.exp z ^ 2 := by
  rw [two_mul, Complex.exp_add, sq]
private lemma scalar_dtilde_coeff1 (η u v : ℂ) :
    b (2 * u) * b (2 * η) + b (u - v - η) * b (u + v - η) = b (u - v + η) * b (u + v + η) := by
  simp only [b_eq_exp_sub, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, neg_add, neg_neg,
    exp_two_mul]; field_simp [Complex.exp_ne_zero]; ring
private lemma scalar_dtilde_coeff2 (η u v : ℂ) :
    b (2 * u) * b (u + v + η) - b η * b (u - v) = b (2 * u + η) * b (u + v) := by
  simp only [b_eq_exp_sub, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, neg_add, neg_neg,
    exp_two_mul]; field_simp [Complex.exp_ne_zero]; ring
private lemma scalar_dtilde_coeff3 (η u v : ℂ) :
    b (2 * u) * b (2 * v) * b (u - v + 2 * η) - b (2 * v) * b η * b (u + v - η) -
        b η * b (2 * u + η) * b (u + v) = b (2 * u + η) * b (2 * v - η) * b (u - v) := by
  simp only [b_eq_exp_sub, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, neg_add, neg_neg,
    exp_two_mul]; field_simp [Complex.exp_ne_zero]; ring

private lemma doubleD_mul_doubleB_of_ne_aux (η ξ u v : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (h1 : b (u - v) ≠ 0) (h2 : b (u + v) ≠ 0) (h5 : b (u + v - η) ≠ 0) :
    doubleD η u ξ t * doubleB η v ξ t =
      (b (u - v + η) * b (u + v + η) / (b (u - v) * b (u + v))) •
          (doubleB η v ξ t * doubleD η u ξ t) -
        (b (2 * η) * b η / (b (u - v) * b (u + v))) •
          (doubleB η v ξ t * doubleA η u ξ t) -
        (b η * b (u + v + η) / (b (u - v) * b (u + v))) •
          (doubleB η u ξ t * doubleD η v ξ t) +
        (b (u - v + 2 * η) * b η / (b (u - v) * b (u + v))) •
          (doubleB η u ξ t * doubleA η v ξ t) := by
  have h1' : b (v - u) ≠ 0 := by rw [show v - u = -(u - v) by ring, b_neg]; exact neg_ne_zero.mpr h1
  have h2' : b (v + u) ≠ 0 := by rwa [add_comm]
  have hAB1 := doubleA_mul_doubleB η ξ u v t h1 h2
  have hAB2 := doubleA_mul_doubleB η ξ v u t h1' h2'
  have hden : -(b (u - v - η) * b (u - v + η)) - b η ^ 2 = -b (u - v) ^ 2 := by
    have h := b_add_mul_b_sub (u - v) η; rw [mul_comm (b (u - v + η))] at h; rw [h]; ring
  have hnum1 : b (u + v) ^ 2 - b η ^ 2 = b (u + v + η) * b (u + v - η) :=
    (b_add_mul_b_sub (u + v) η).symm
  have hnum2 : b (u - v + η) ^ 2 - b η ^ 2 = b (u - v + 2 * η) * b (u - v) := by
    simpa [show u - v + η + η = u - v + 2 * η by ring, show u - v + η - η = u - v by ring] using
      (b_add_mul_b_sub (u - v + η) η).symm
  refine Matrix.ext fun σ σ' ↦ ?_
  have e3 := congrFun (congrFun (refl_entry_01_11 η ξ u v t) σ) σ'
  have e3s := congrFun (congrFun (refl_entry_01_11 η ξ v u t) σ) σ'
  have eAB1 := congrFun (congrFun hAB1 σ) σ'; have eAB2 := congrFun (congrFun hAB2 σ) σ'
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      at e3 e3s eAB1 eAB2 ⊢
  rw [show v - u + η = -(u - v - η) by ring, show v - u = -(u - v) by ring, add_comm v u,
    b_neg, b_neg] at e3s
  rw [show v - u - η = -(u - v + η) by ring, show v - u = -(u - v) by ring, add_comm v u,
    b_neg, b_neg] at eAB2
  have cAB1 : b (u - v) * b (u + v) * (doubleA η u ξ t * doubleB η v ξ t) σ σ' =
      b (u - v - η) * b (u + v - η) * (doubleB η v ξ t * doubleA η u ξ t) σ σ' +
        b η * b (u + v - η) * (doubleB η u ξ t * doubleA η v ξ t) σ σ' -
        b η * b (u - v) * (doubleB η u ξ t * doubleD η v ξ t) σ σ' := by
    rw [eAB1]; field_simp [h1, h2]
  have cAB2 : b (u - v) * b (u + v) * (doubleA η v ξ t * doubleB η u ξ t) σ σ' =
      b (u - v + η) * b (u + v - η) * (doubleB η u ξ t * doubleA η v ξ t) σ σ' -
        b η * b (u + v - η) * (doubleB η v ξ t * doubleA η u ξ t) σ σ' -
        b η * b (u - v) * (doubleB η v ξ t * doubleD η u ξ t) σ σ' := by
    rw [eAB2]; field_simp [h1, h2]; ring
  have hshift : b (u - v) * b (2 * η) - b (u - v + η) * b η - b (u - v - η) * b η = 0 := by
    simp only [b_eq_exp_sub, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, neg_add, neg_neg,
      exp_two_mul]; field_simp [Complex.exp_ne_zero]; ring
  have hpoly : (b (u - v) * b (u + v - η)) *
        (b (u - v) * b (u + v) * (doubleD η u ξ t * doubleB η v ξ t) σ σ') =
      (b (u - v) * b (u + v - η)) * (b (u - v + η) * b (u + v + η) *
        (doubleB η v ξ t * doubleD η u ξ t) σ σ' - b (2 * η) * b η *
        (doubleB η v ξ t * doubleA η u ξ t) σ σ' - b η * b (u + v + η) *
        (doubleB η u ξ t * doubleD η v ξ t) σ σ' + b (u - v + 2 * η) * b η *
        (doubleB η u ξ t * doubleA η v ξ t) σ σ') := by
    linear_combination b (u + v) * b (u - v + η) * e3s + b (u + v) * b η * e3 +
      (b η * b (u - v + η)) * cAB2 + (-b η ^ 2) * cAB1 +
      (b (u + v) * b (u + v - η) * (doubleD η u ξ t * doubleB η v ξ t) σ σ') * hden +
      (b (u - v) * b (u - v + η) * (doubleB η v ξ t * doubleD η u ξ t) σ σ') * hnum1 +
      (b (u + v - η) * b η * (doubleB η v ξ t * doubleA η u ξ t) σ σ') * hshift +
      (-b η * b (u - v) * (doubleB η u ξ t * doubleD η v ξ t) σ σ') * hnum1 +
      (b η * b (u + v - η) * (doubleB η u ξ t * doubleA η v ξ t) σ σ') * hnum2
  have hmul := mul_left_cancel₀ (mul_ne_zero h1 h5) hpoly
  rw [show (doubleD η u ξ t * doubleB η v ξ t) σ σ' =
    (b (u - v) * b (u + v) * (doubleD η u ξ t * doubleB η v ξ t) σ σ') / (b (u - v) * b (u + v))
    by field_simp [h1, h2], hmul]; ring

/-- Second Sklyanin commutation relation for $\mathcal{D}(u) \mathcal{B}(v)$ (`ReflectingBC12.tex`,
Section 2.2, with the exact minus sign on the $\mathcal{B}(u) \mathcal{D}(v)$ term), requiring only
the genuine denominator conditions $b(u - v) \neq 0$ and $b(u + v) \neq 0$. -/
theorem doubleD_mul_doubleB (η ξ u v : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (h1 : b (u - v) ≠ 0) (h2 : b (u + v) ≠ 0) :
    doubleD η u ξ t * doubleB η v ξ t =
      (b (u - v + η) * b (u + v + η) / (b (u - v) * b (u + v))) •
          (doubleB η v ξ t * doubleD η u ξ t) -
        (b (2 * η) * b η / (b (u - v) * b (u + v))) •
          (doubleB η v ξ t * doubleA η u ξ t) -
        (b η * b (u + v + η) / (b (u - v) * b (u + v))) •
          (doubleB η u ξ t * doubleD η v ξ t) +
        (b (u - v + 2 * η) * b η / (b (u - v) * b (u + v))) •
          (doubleB η u ξ t * doubleA η v ξ t) := by
  have hsh : Continuous (fun ε : ℝ ↦ u + (ε : ℂ)) := continuous_const.add Complex.continuous_ofReal
  have hb_sub : ContinuousAt (fun ε : ℝ ↦ b (u + (ε : ℂ) - v)) 0 :=
    (continuous_b_aux.comp (hsh.sub continuous_const)).continuousAt
  have hb_add : ContinuousAt (fun ε : ℝ ↦ b (u + (ε : ℂ) + v)) 0 :=
    (continuous_b_aux.comp (hsh.add continuous_const)).continuousAt
  have hden0 : b (u + ((0 : ℝ) : ℂ) - v) * b (u + ((0 : ℝ) : ℂ) + v) ≠ 0 := by
    simpa using mul_ne_zero h1 h2
  have hL : ContinuousAt (fun ε : ℝ ↦ doubleD η (u + (ε : ℂ)) ξ t * doubleB η v ξ t) 0 :=
    (((continuous_doubleD_aux η ξ t).comp hsh).mul continuous_const).continuousAt
  have hR : ContinuousAt (fun ε : ℝ ↦
      (b (u + (ε : ℂ) - v + η) * b (u + (ε : ℂ) + v + η) /
          (b (u + (ε : ℂ) - v) * b (u + (ε : ℂ) + v))) •
          (doubleB η v ξ t * doubleD η (u + (ε : ℂ)) ξ t) -
        (b (2 * η) * b η / (b (u + (ε : ℂ) - v) * b (u + (ε : ℂ) + v))) •
          (doubleB η v ξ t * doubleA η (u + (ε : ℂ)) ξ t) -
        (b η * b (u + (ε : ℂ) + v + η) / (b (u + (ε : ℂ) - v) * b (u + (ε : ℂ) + v))) •
          (doubleB η (u + (ε : ℂ)) ξ t * doubleD η v ξ t) +
        (b (u + (ε : ℂ) - v + 2 * η) * b η / (b (u + (ε : ℂ) - v) * b (u + (ε : ℂ) + v))) •
          (doubleB η (u + (ε : ℂ)) ξ t * doubleA η v ξ t)) 0 := by
    have hc1 : ContinuousAt (fun ε : ℝ ↦ b (u + (ε : ℂ) - v + η) * b (u + (ε : ℂ) + v + η) /
        (b (u + (ε : ℂ) - v) * b (u + (ε : ℂ) + v))) 0 :=
      (((continuous_b_aux.comp ((hsh.sub continuous_const).add continuous_const)).mul
        (continuous_b_aux.comp ((hsh.add continuous_const).add continuous_const))).continuousAt).div
        (hb_sub.mul hb_add) hden0
    have hc2 : ContinuousAt (fun ε : ℝ ↦
        b (2 * η) * b η / (b (u + (ε : ℂ) - v) * b (u + (ε : ℂ) + v))) 0 :=
      continuousAt_const.div (hb_sub.mul hb_add) hden0
    have hc3 : ContinuousAt (fun ε : ℝ ↦ b η * b (u + (ε : ℂ) + v + η) /
        (b (u + (ε : ℂ) - v) * b (u + (ε : ℂ) + v))) 0 :=
      ((continuous_const.mul
        (continuous_b_aux.comp ((hsh.add continuous_const).add continuous_const))).continuousAt).div
        (hb_sub.mul hb_add) hden0
    have hc4 : ContinuousAt (fun ε : ℝ ↦ b (u + (ε : ℂ) - v + 2 * η) * b η /
        (b (u + (ε : ℂ) - v) * b (u + (ε : ℂ) + v))) 0 :=
      (((continuous_b_aux.comp ((hsh.sub continuous_const).add continuous_const)).mul
        continuous_const).continuousAt).div (hb_sub.mul hb_add) hden0
    have hBD : ContinuousAt (fun ε : ℝ ↦ doubleB η v ξ t * doubleD η (u + (ε : ℂ)) ξ t) 0 :=
      (continuous_const.mul ((continuous_doubleD_aux η ξ t).comp hsh)).continuousAt
    have hBA : ContinuousAt (fun ε : ℝ ↦ doubleB η v ξ t * doubleA η (u + (ε : ℂ)) ξ t) 0 :=
      (continuous_const.mul ((continuous_doubleA_aux η ξ t).comp hsh)).continuousAt
    have hBD' : ContinuousAt (fun ε : ℝ ↦ doubleB η (u + (ε : ℂ)) ξ t * doubleD η v ξ t) 0 :=
      (((continuous_doubleB_aux η ξ t).comp hsh).mul continuous_const).continuousAt
    have hBA' : ContinuousAt (fun ε : ℝ ↦ doubleB η (u + (ε : ℂ)) ξ t * doubleA η v ξ t) 0 :=
      (((continuous_doubleB_aux η ξ t).comp hsh).mul continuous_const).continuousAt
    exact (((hc1.smul hBD).sub (hc2.smul hBA)).sub (hc3.smul hBD')).add (hc4.smul hBA')
  have heq : ∀ᶠ ε : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
      doubleD η (u + (ε : ℂ)) ξ t * doubleB η v ξ t =
        (b (u + (ε : ℂ) - v + η) * b (u + (ε : ℂ) + v + η) /
            (b (u + (ε : ℂ) - v) * b (u + (ε : ℂ) + v))) •
            (doubleB η v ξ t * doubleD η (u + (ε : ℂ)) ξ t) -
          (b (2 * η) * b η / (b (u + (ε : ℂ) - v) * b (u + (ε : ℂ) + v))) •
            (doubleB η v ξ t * doubleA η (u + (ε : ℂ)) ξ t) -
          (b η * b (u + (ε : ℂ) + v + η) / (b (u + (ε : ℂ) - v) * b (u + (ε : ℂ) + v))) •
            (doubleB η (u + (ε : ℂ)) ξ t * doubleD η v ξ t) +
          (b (u + (ε : ℂ) - v + 2 * η) * b η / (b (u + (ε : ℂ) - v) * b (u + (ε : ℂ) + v))) •
            (doubleB η (u + (ε : ℂ)) ξ t * doubleA η v ξ t) := by
    filter_upwards [eventually_b_add_mul_real_ne_zero (u - v) one_ne_zero,
      eventually_b_add_mul_real_ne_zero (u + v) one_ne_zero,
      eventually_b_add_mul_real_ne_zero (u + v - η) one_ne_zero] with ε he1 he2 he5
    refine doubleD_mul_doubleB_of_ne_aux η ξ (u + (ε : ℂ)) v t ?_ ?_ ?_
    · simpa [show u + (ε : ℂ) - v = (u - v) + ((1 * ε : ℝ) : ℂ) by push_cast; ring] using he1
    · simpa [show u + (ε : ℂ) + v = (u + v) + ((1 * ε : ℝ) : ℂ) by push_cast; ring] using he2
    · simpa [show u + (ε : ℂ) + v - η = (u + v - η) + ((1 * ε : ℝ) : ℂ) by push_cast; ring]
        using he5
  simpa using eq_of_eventually_realShift hL hR heq

/-- Sklyanin commutation relation for the shifted diagonal operator
$\tilde{\mathcal{D}}(u) \mathcal{B}(v)$ (`ReflectingBC12.tex`, Section 2.2), requiring only
the genuine denominator conditions $b(u - v) \neq 0$, $b(u + v) \neq 0$, and $b(2v) \neq 0$. -/
theorem doubleDTilde_mul_doubleB (η ξ u v : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (h1 : b (u - v) ≠ 0) (h2 : b (u + v) ≠ 0) (h6 : b (2 * v) ≠ 0) :
    doubleDTilde η u ξ t * doubleB η v ξ t =
      (b (u - v + η) * b (u + v + η) / (b (u - v) * b (u + v))) •
          (doubleB η v ξ t * doubleDTilde η u ξ t) +
        (b η * b (2 * u + η) * b (2 * v - η) / (b (u + v) * b (2 * v))) •
          (doubleB η u ξ t * doubleA η v ξ t) -
        (b η * b (2 * u + η) / (b (u - v) * b (2 * v))) •
          (doubleB η u ξ t * doubleDTilde η v ξ t) := by
  refine Matrix.ext fun σ σ' ↦ ?_
  have eDB := congrFun (congrFun (doubleD_mul_doubleB η ξ u v t h1 h2) σ) σ'
  have eAB := congrFun (congrFun (doubleA_mul_doubleB η ξ u v t h1 h2) σ) σ'
  simp only [doubleDTilde_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at eDB eAB ⊢
  rw [eDB, eAB]; field_simp [h1, h2, h6]
  linear_combination (-b η * b (2 * v) * (doubleB η v ξ t * doubleA η u ξ t) σ σ') *
      scalar_dtilde_coeff1 η u v + (-b η * b (2 * v) * (doubleB η u ξ t * doubleD η v ξ t) σ σ') *
      scalar_dtilde_coeff2 η u v + (b η * (doubleB η u ξ t * doubleA η v ξ t) σ σ') *
      scalar_dtilde_coeff3 η u v

/-! ### Pseudovacuum Action and Eigenvalues -/

private lemma laxMatrix_diag_spinBasisVec (η x s : ℂ) (N : ℕ) (i : Fin N) (a b0 : Fin 2) :
    laxMatrix η x s N i a a *ᵥ spinBasisVec (fun _ ↦ b0) =
      (rMatrix η (x - s) (a, b0) (a, b0)) • spinBasisVec (fun _ ↦ b0) := by
  ext σ; simp only [mulVec_spinBasisVec, laxMatrix_apply, Pi.smul_apply, spinBasisVec_apply,
    smul_eq_mul]
  by_cases hσ : σ = fun _ ↦ b0
  · subst hσ; simp
  · simp only [hσ, ↓reduceIte, mul_zero]; split_ifs with hoff
    · have hne : σ i ≠ b0 := fun hi ↦ hσ (funext fun j ↦ if hj : j = i then hj ▸ hi else hoff j hj)
      fin_cases b0 <;>
        (match hval : σ i with | 0 => simp_all [rMatrix_def] | 1 => simp_all [rMatrix_def])
    · rfl

private lemma laxMatrix_offdiag_spinBasisVec (η x s : ℂ) (N : ℕ) (i : Fin N)
    {a c b0 : Fin 2} (hac : a ≠ c) (hcb : c = b0) :
    laxMatrix η x s N i a c *ᵥ spinBasisVec (fun _ ↦ b0) = 0 := by
  subst hcb; ext σ; simp only [mulVec_spinBasisVec, laxMatrix_apply, Pi.zero_apply]
  split_ifs with h
  · fin_cases a <;> fin_cases c <;> (try exact (hac rfl).elim) <;>
      (match hσ : σ i with | 0 => simp [rMatrix_def] | 1 => simp [rMatrix_def])
  · rfl

theorem singleRowMonodromy_succ_entry (η x : ℂ) {N : ℕ} (t : Fin (N + 1) → ℂ) (a c : Fin 2) :
    singleRowMonodromy η x t a c =
      laxMatrix η x (t (Fin.last N)) (N + 1) (Fin.last N) a 0 *
        liftInitOp (singleRowMonodromy η x (Fin.init t) 0 c) +
      laxMatrix η x (t (Fin.last N)) (N + 1) (Fin.last N) a 1 *
        liftInitOp (singleRowMonodromy η x (Fin.init t) 1 c) := by
  have h := congrFun (congrFun (singleRowMonodromy_succ η x t) a) c
  simpa only [Matrix.mul_apply, Fin.sum_univ_two, liftInitOpMatrix_apply] using h

/-- Annihilation of the all-down pseudovacuum $\Omega = e_-^{\otimes N}$ by $B(x)$. -/
theorem monoB_omegaVec (η x : ℂ) : {N : ℕ} → (t : Fin N → ℂ) → monoB η x t *ᵥ omegaVec N = 0
  | 0, _ => by simp [monoB]
  | N + 1, t => by
    rw [monoB, singleRowMonodromy_succ_entry, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      omegaVec_def, liftInitOp_mulVec_spinBasisVec 1
        (by rw [← omegaVec_def, ← monoB_def, monoB_omegaVec, zero_smul]),
      zero_smul, Matrix.mulVec_zero, zero_add, laxMatrix_last_comm_liftInitOp,
      ← Matrix.mulVec_mulVec, laxMatrix_offdiag_spinBasisVec _ _ _ _ _ (by decide) rfl,
      Matrix.mulVec_zero]

/-- Eigenvalue action $A(x) \Omega = \left(\prod_{i=1}^N b(x - t_i)\right) \Omega$. -/
theorem monoA_omegaVec (η x : ℂ) :
    {N : ℕ} → (t : Fin N → ℂ) → monoA η x t *ᵥ omegaVec N = (∏ i, b (x - t i)) • omegaVec N
  | 0, _ => by simp [monoA]
  | N + 1, t => by
    rw [monoA, singleRowMonodromy_succ_entry, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      omegaVec_def, liftInitOp_mulVec_spinBasisVec 1
        (by simpa [monoA, omegaVec_def] using monoA_omegaVec η x (Fin.init t)),
      Matrix.mulVec_smul, laxMatrix_diag_spinBasisVec, rMatrix_apply_01_01, smul_smul,
      laxMatrix_last_comm_liftInitOp, ← Matrix.mulVec_mulVec,
      laxMatrix_offdiag_spinBasisVec _ _ _ _ _ (by decide) rfl, Matrix.mulVec_zero, add_zero,
      ← omegaVec_def]
    simp only [Fin.init_def, Fin.prod_univ_castSucc, mul_comm]

/-- Eigenvalue action $D(x) \Omega = \left(\prod_{i=1}^N b(x - t_i + \eta)\right) \Omega$. -/
theorem monoD_omegaVec (η x : ℂ) :
    {N : ℕ} → (t : Fin N → ℂ) → monoD η x t *ᵥ omegaVec N = (∏ i, b (x - t i + η)) • omegaVec N
  | 0, _ => by simp [monoD]
  | N + 1, t => by
    rw [monoD, singleRowMonodromy_succ_entry, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, omegaVec_def, liftInitOp_mulVec_spinBasisVec 1
        (by rw [← omegaVec_def, ← monoB_def, monoB_omegaVec, zero_smul]),
      zero_smul, Matrix.mulVec_zero, zero_add, liftInitOp_mulVec_spinBasisVec 1
        (by simpa [monoD, omegaVec_def] using monoD_omegaVec η x (Fin.init t)),
      Matrix.mulVec_smul, laxMatrix_diag_spinBasisVec, rMatrix_apply_11_11, smul_smul,
      ← omegaVec_def]
    simp only [Fin.init_def, Fin.prod_univ_castSucc, mul_comm]

/-- Annihilation of the all-up reference state $\Omega_+ = e_+^{\otimes N}$ by $C(x)$. -/
theorem monoC_omegaPlusVec (η x : ℂ) :
    {N : ℕ} → (t : Fin N → ℂ) → monoC η x t *ᵥ omegaPlusVec N = 0
  | 0, _ => by simp [monoC]
  | N + 1, t => by
    rw [monoC, singleRowMonodromy_succ_entry, Matrix.add_mulVec, laxMatrix_last_comm_liftInitOp,
      ← Matrix.mulVec_mulVec, omegaPlusVec_def,
      laxMatrix_offdiag_spinBasisVec _ _ _ _ _ (by decide) rfl, Matrix.mulVec_zero, zero_add,
      ← Matrix.mulVec_mulVec, liftInitOp_mulVec_spinBasisVec 0
        (by rw [← omegaPlusVec_def, ← monoC_def, monoC_omegaPlusVec, zero_smul]),
      zero_smul, Matrix.mulVec_zero]

/-- Eigenvalue action $A(x) \Omega_+ = \left(\prod_{i=1}^N b(x - t_i + \eta)\right) \Omega_+$. -/
theorem monoA_omegaPlusVec (η x : ℂ) :
    {N : ℕ} → (t : Fin N → ℂ) →
      monoA η x t *ᵥ omegaPlusVec N = (∏ i, b (x - t i + η)) • omegaPlusVec N
  | 0, _ => by simp [monoA]
  | N + 1, t => by
    rw [monoA, singleRowMonodromy_succ_entry, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, omegaPlusVec_def, liftInitOp_mulVec_spinBasisVec 0
        (by simpa [monoA, omegaPlusVec_def] using monoA_omegaPlusVec η x (Fin.init t)),
      Matrix.mulVec_smul, liftInitOp_mulVec_spinBasisVec 0
        (by rw [← omegaPlusVec_def, ← monoC_def, monoC_omegaPlusVec, zero_smul]),
      zero_smul, laxMatrix_diag_spinBasisVec, rMatrix_apply_00_00, smul_smul,
      Matrix.mulVec_zero, add_zero, ← omegaPlusVec_def]
    simp only [Fin.init_def, Fin.prod_univ_castSucc, mul_comm]

/-- Eigenvalue action $D(x) \Omega_+ = \left(\prod_{i=1}^N b(x - t_i)\right) \Omega_+$. -/
theorem monoD_omegaPlusVec (η x : ℂ) :
    {N : ℕ} → (t : Fin N → ℂ) →
      monoD η x t *ᵥ omegaPlusVec N = (∏ i, b (x - t i)) • omegaPlusVec N
  | 0, _ => by simp [monoD]
  | N + 1, t => by
    rw [monoD, singleRowMonodromy_succ_entry, Matrix.add_mulVec, laxMatrix_last_comm_liftInitOp,
      ← Matrix.mulVec_mulVec, omegaPlusVec_def,
      laxMatrix_offdiag_spinBasisVec _ _ _ _ _ (by decide) rfl, Matrix.mulVec_zero, zero_add,
      ← Matrix.mulVec_mulVec, liftInitOp_mulVec_spinBasisVec 0
        (by simpa [monoD, omegaPlusVec_def] using monoD_omegaPlusVec η x (Fin.init t)),
      Matrix.mulVec_smul, laxMatrix_diag_spinBasisVec, rMatrix_apply_10_10, smul_smul,
      ← omegaPlusVec_def]
    simp only [Fin.init_def, Fin.prod_univ_castSucc, mul_comm]

private lemma doubleRowMonodromy_entry_simp (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) (a c : Fin 2) :
    doubleRowMonodromy η u ξ t a c =
      b (u - η / 2 + ξ) • (pauliSigma2 0 1 •
        (pauliSigma2 0 c • (singleRowMonodromy η u t a 0 * singleRowMonodromy η (-u) t 0 1) +
         pauliSigma2 1 c • (singleRowMonodromy η u t a 0 * singleRowMonodromy η (-u) t 1 1))) -
      b (u - η / 2 - ξ) • (pauliSigma2 1 0 •
        (pauliSigma2 0 c • (singleRowMonodromy η u t a 1 * singleRowMonodromy η (-u) t 0 0) +
         pauliSigma2 1 c • (singleRowMonodromy η u t a 1 * singleRowMonodromy η (-u) t 1 0))) := by
  simp only [doubleRowMonodromy_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
    auxTranspose_apply, Matrix.diagonal_apply, kMatrix_def, pauliSigma2_00, pauliSigma2_01,
    pauliSigma2_10, pauliSigma2_11, one_ne_zero, zero_ne_one, ↓reduceIte,
    ← Algebra.smul_def, ← Algebra.commutes, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_smul, add_zero, zero_add, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    ← monoA_def, ← monoB_def, ← monoC_def, ← monoD_def]
  module

theorem doubleA_expand (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleA η u ξ t = b (u - η / 2 + ξ) • (monoA η u t * monoD η (-u) t) +
      b (u - η / 2 - ξ) • (monoB η u t * monoC η (-u) t) := by
  have h := doubleRowMonodromy_entry_simp η u ξ t 0 0
  simp only [pauliSigma2_00, pauliSigma2_01, pauliSigma2_10, zero_smul, zero_add, smul_smul] at h
  rw [doubleA_def, h, sub_eq_add_neg, ← neg_smul]
  congr 1 <;> (congr 1; linear_combination -b _ * Complex.I_sq)
theorem doubleB_expand (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleB η u ξ t = -b (u - η / 2 + ξ) • (monoA η u t * monoB η (-u) t) -
      b (u - η / 2 - ξ) • (monoB η u t * monoA η (-u) t) := by
  have h := doubleRowMonodromy_entry_simp η u ξ t 0 1
  simp only [pauliSigma2_01, pauliSigma2_10, pauliSigma2_11, zero_smul, add_zero, smul_smul] at h
  rw [doubleB_def, h]; congr 1 <;> (congr 1; ring_nf; simp only [Complex.I_sq]; ring)
theorem doubleC_expand (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleC η u ξ t = b (u - η / 2 + ξ) • (monoC η u t * monoD η (-u) t) +
      b (u - η / 2 - ξ) • (monoD η u t * monoC η (-u) t) := by
  have h := doubleRowMonodromy_entry_simp η u ξ t 1 0
  simp only [pauliSigma2_00, pauliSigma2_01, pauliSigma2_10, zero_smul, zero_add, smul_smul] at h
  rw [doubleC_def, h, sub_eq_add_neg, ← neg_smul]
  congr 1 <;> (congr 1; linear_combination -b _ * Complex.I_sq)
theorem doubleD_expand (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleD η u ξ t = -b (u - η / 2 + ξ) • (monoC η u t * monoB η (-u) t) -
      b (u - η / 2 - ξ) • (monoD η u t * monoA η (-u) t) := by
  have h := doubleRowMonodromy_entry_simp η u ξ t 1 1
  simp only [pauliSigma2_01, pauliSigma2_10, pauliSigma2_11, zero_smul, add_zero, smul_smul] at h
  rw [doubleD_def, h]; congr 1 <;> (congr 1; ring_nf; simp only [Complex.I_sq]; ring)

/-- Annihilation of $\Omega = e_-^{\otimes N}$ by $\mathcal{B}(u)$ and
$\Omega_+ = e_+^{\otimes N}$ by $\mathcal{C}(u)$. -/
theorem doubleB_omegaVec (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleB η u ξ t *ᵥ omegaVec N = 0 := by
  simp only [doubleB_expand, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    monoB_omegaVec, monoA_omegaVec, Matrix.mulVec_zero, Matrix.mulVec_smul, smul_zero, sub_self]
theorem doubleC_omegaPlusVec (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleC η u ξ t *ᵥ omegaPlusVec N = 0 := by
  simp only [doubleC_expand, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    monoC_omegaPlusVec, monoD_omegaPlusVec, Matrix.mulVec_zero, Matrix.mulVec_smul,
    smul_zero, add_zero]

private lemma monoB_mul_monoC_omegaVec (η u : ℂ) {N : ℕ} (t : Fin N → ℂ) (hb : b (2 * u) ≠ 0) :
    (monoB η u t * monoC η (-u) t) *ᵥ omegaVec N =
      ((b η / b (2 * u)) * ((∏ i, b (u - t i)) * (∏ i, b (-u - t i + η)) -
        (∏ i, b (-u - t i)) * (∏ i, b (u - t i + η)))) • omegaVec N := by
  have hrtt := congrFun (congrFun (rtt_relation η u (-u) t) (0, 1)) (1, 0)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, auxR12_apply, aux1_apply,
    aux2_apply, rMatrix_def, Matrix.of_apply, Prod.mk.injEq, ← Algebra.smul_def,
    ← Algebra.commutes, show u - -u = 2 * u by ring] at hrtt; norm_num at hrtt
  have hvec := congrArg (fun M : QuantumOp N ↦ M *ᵥ omegaVec N) hrtt
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← monoA_def, ← monoB_def, ← monoC_def,
    ← monoD_def, ← Matrix.mulVec_mulVec, monoB_omegaVec, monoA_omegaVec, monoD_omegaVec,
    Matrix.mulVec_zero, Matrix.mulVec_smul, smul_zero, add_zero, smul_smul] at hvec
  rw [← Matrix.mulVec_mulVec]; refine smul_right_injective (SpinChainHilbert N) hb ?_
  ext σ; have hσ := congrFun hvec σ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hσ ⊢
  linear_combination hσ + (((∏ i, b (-u - t i)) * (∏ i, b (u - t i + η)) -
    (∏ i, b (u - t i)) * (∏ i, b (-u - t i + η))) * omegaVec N σ) * (mul_div_cancel₀ (b η) hb)

/-- Eigenvalue action of $\mathcal{A}(u)$ on $\Omega = e_-^{\otimes N}$ (for $b(2u) \neq 0$). -/
theorem doubleA_omegaVec (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) (hb : b (2 * u) ≠ 0) :
    doubleA η u ξ t *ᵥ omegaVec N =
      ((b (u - η / 2 + ξ) + (b η / b (2 * u)) * b (u - η / 2 - ξ)) *
          (∏ i, b (u - t i)) * (∏ i, b (-u - t i + η)) -
        (b η / b (2 * u)) * b (u - η / 2 - ξ) * (∏ i, b (-u - t i)) * (∏ i, b (u - t i + η))) •
      omegaVec N := by
  rw [doubleA_expand, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    monoB_mul_monoC_omegaVec η u t hb, ← Matrix.mulVec_mulVec, monoD_omegaVec, Matrix.mulVec_smul,
    monoA_omegaVec, smul_smul, smul_smul, smul_smul, ← add_smul]; congr 1; ring

/-- Eigenvalue action of $\tilde{\mathcal{D}}(u)$ on $\Omega = e_-^{\otimes N}$
(for $b(2u) \neq 0$). -/
theorem doubleDTilde_omegaVec (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) (hb : b (2 * u) ≠ 0) :
    doubleDTilde η u ξ t *ᵥ omegaVec N =
      (-((b (2 * u) ^ 2 - b η ^ 2) / b (2 * u)) * b (u - η / 2 - ξ) *
          (∏ i, b (u - t i + η)) * (∏ i, b (-u - t i)) -
        b η * (b (u - η / 2 + ξ) + (b η / b (2 * u)) * b (u - η / 2 - ξ)) *
          (∏ i, b (u - t i)) * (∏ i, b (-u - t i + η))) • omegaVec N := by
  have hD : doubleD η u ξ t *ᵥ omegaVec N =
      (-b (u - η / 2 - ξ) * (∏ i, b (u - t i + η)) * (∏ i, b (-u - t i))) • omegaVec N := by
    simp only [doubleD_expand, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      monoB_omegaVec, monoA_omegaVec, monoD_omegaVec, Matrix.mulVec_zero, Matrix.mulVec_smul,
      smul_zero, zero_sub, smul_smul, ← neg_smul]; congr 1; ring
  rw [doubleDTilde_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    hD, doubleA_omegaVec η u ξ t hb, smul_smul, smul_smul, ← sub_smul]
  congr 1; field_simp [hb]; ring

/-- Eigenvalue action of $\mathcal{A}(u)$ on $\Omega_+ = e_+^{\otimes N}$. -/
theorem doubleA_omegaPlusVec (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleA η u ξ t *ᵥ omegaPlusVec N =
      (b (u - η / 2 + ξ) * (∏ i, b (u - t i + η)) * (∏ i, b (-u - t i))) • omegaPlusVec N := by
  simp only [doubleA_expand, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    monoC_omegaPlusVec, monoD_omegaPlusVec, monoA_omegaPlusVec, Matrix.mulVec_zero,
    Matrix.mulVec_smul, smul_zero, add_zero, smul_smul]; congr 1; ring

private lemma monoC_mul_monoB_omegaPlusVec (η u : ℂ) {N : ℕ} (t : Fin N → ℂ) (hb : b (2 * u) ≠ 0) :
    (monoC η u t * monoB η (-u) t) *ᵥ omegaPlusVec N =
      ((b η / b (2 * u)) * ((∏ i, b (u - t i)) * (∏ i, b (-u - t i + η)) -
        (∏ i, b (-u - t i)) * (∏ i, b (u - t i + η)))) • omegaPlusVec N := by
  have hrtt := congrFun (congrFun (rtt_relation η u (-u) t) (1, 0)) (0, 1)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, auxR12_apply, aux1_apply,
    aux2_apply, rMatrix_def, Matrix.of_apply, Prod.mk.injEq, ← Algebra.smul_def,
    ← Algebra.commutes, show u - -u = 2 * u by ring] at hrtt; norm_num at hrtt
  have hvec := congrArg (fun M : QuantumOp N ↦ M *ᵥ omegaPlusVec N) hrtt
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← monoA_def, ← monoB_def, ← monoC_def,
    ← monoD_def, ← Matrix.mulVec_mulVec, monoC_omegaPlusVec, monoA_omegaPlusVec,
    monoD_omegaPlusVec, Matrix.mulVec_zero, Matrix.mulVec_smul, smul_zero, zero_add,
    smul_smul] at hvec
  rw [← Matrix.mulVec_mulVec]; refine smul_right_injective (SpinChainHilbert N) hb ?_
  ext σ; have hσ := congrFun hvec σ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hσ ⊢
  linear_combination hσ + (((∏ i, b (-u - t i)) * (∏ i, b (u - t i + η)) -
    (∏ i, b (u - t i)) * (∏ i, b (-u - t i + η))) * omegaPlusVec N σ) * (mul_div_cancel₀ (b η) hb)

private lemma doubleDTilde_omegaPlusVec_of_ne_aux (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (hb : b (2 * u) ≠ 0) :
    doubleDTilde η u ξ t *ᵥ omegaPlusVec N =
      (-(b η * b (u - η / 2 + ξ) + b (2 * u) * b (u - η / 2 - ξ)) *
          (∏ i, b (-u - t i + η)) * (∏ i, b (u - t i))) • omegaPlusVec N := by
  have hD : doubleD η u ξ t *ᵥ omegaPlusVec N =
      (-b (u - η / 2 + ξ) * ((b η / b (2 * u)) * ((∏ i, b (u - t i)) * (∏ i, b (-u - t i + η)) -
          (∏ i, b (-u - t i)) * (∏ i, b (u - t i + η)))) -
        b (u - η / 2 - ξ) * (∏ i, b (u - t i)) * (∏ i, b (-u - t i + η))) • omegaPlusVec N := by
    rw [doubleD_expand, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      monoC_mul_monoB_omegaPlusVec η u t hb, ← Matrix.mulVec_mulVec, monoA_omegaPlusVec,
      Matrix.mulVec_smul, monoD_omegaPlusVec, smul_smul, smul_smul, smul_smul, ← sub_smul]
    congr 1; ring
  rw [doubleDTilde_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    hD, doubleA_omegaPlusVec, smul_smul, smul_smul, ← sub_smul]; congr 1; field_simp [hb]; ring

/-- Eigenvalue action of $\tilde{\mathcal{D}}(u)$ on $\Omega_+ = e_+^{\otimes N}$ for all
spectral parameters $u \in \mathbb{C}$ (`ReflectingBC12.tex`, Section 2.2). -/
theorem doubleDTilde_omegaPlusVec (η u ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    doubleDTilde η u ξ t *ᵥ omegaPlusVec N =
      (-(b η * b (u - η / 2 + ξ) + b (2 * u) * b (u - η / 2 - ξ)) *
          (∏ i, b (-u - t i + η)) * (∏ i, b (u - t i))) • omegaPlusVec N := by
  have hsh : Continuous (fun ε : ℝ ↦ u + (ε : ℂ)) := continuous_const.add Complex.continuous_ofReal
  have hL : Continuous (fun ε : ℝ ↦ doubleDTilde η (u + (ε : ℂ)) ξ t *ᵥ omegaPlusVec N) := by
    refine continuous_pi fun σ ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    have hterm : ∀ τ : Fin N → Fin 2, Continuous (fun ε : ℝ ↦
        doubleDTilde η (u + (ε : ℂ)) ξ t σ τ * omegaPlusVec N τ) := fun τ ↦
      ((continuous_apply τ).comp ((continuous_apply σ).comp
        ((continuous_doubleDTilde_aux η ξ t).comp hsh))).mul continuous_const
    induction (Finset.univ : Finset (Fin N → Fin 2)) using Finset.cons_induction with
    | empty => simp [continuous_const]
    | cons a s _ ih => simp only [Finset.sum_cons]; exact (hterm a).add ih
  have hR : Continuous (fun ε : ℝ ↦
      (-(b η * b (u + (ε : ℂ) - η / 2 + ξ) +
          b (2 * (u + (ε : ℂ))) * b (u + (ε : ℂ) - η / 2 - ξ)) *
        (∏ i, b (-(u + (ε : ℂ)) - t i + η)) *
        (∏ i, b (u + (ε : ℂ) - t i))) • omegaPlusVec N) := by
    have h1 : Continuous (fun ε : ℝ ↦ b (u + (ε : ℂ) - η / 2 + ξ)) :=
      continuous_b_aux.comp ((hsh.sub continuous_const).add continuous_const)
    have h2 : Continuous (fun ε : ℝ ↦ b (2 * (u + (ε : ℂ)))) :=
      continuous_b_aux.comp (continuous_const.mul hsh)
    have h3 : Continuous (fun ε : ℝ ↦ b (u + (ε : ℂ) - η / 2 - ξ)) :=
      continuous_b_aux.comp ((hsh.sub continuous_const).sub continuous_const)
    have h4 : Continuous (fun ε : ℝ ↦ ∏ i, b (-(u + (ε : ℂ)) - t i + η)) := by
      induction (Finset.univ : Finset (Fin N)) using Finset.cons_induction with
      | empty => simp [continuous_const]
      | cons i s _ ih =>
        simp only [Finset.prod_cons]
        exact (continuous_b_aux.comp (((hsh.neg).sub continuous_const).add continuous_const)).mul ih
    have h5 : Continuous (fun ε : ℝ ↦ ∏ i, b (u + (ε : ℂ) - t i)) := by
      induction (Finset.univ : Finset (Fin N)) using Finset.cons_induction with
      | empty => simp [continuous_const]
      | cons i s _ ih =>
        simp only [Finset.prod_cons]
        exact (continuous_b_aux.comp (hsh.sub continuous_const)).mul ih
    exact ((((continuous_const.mul h1).add (h2.mul h3)).neg.mul h4).mul h5).smul continuous_const
  have heq : ∀ᶠ ε : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
      doubleDTilde η (u + (ε : ℂ)) ξ t *ᵥ omegaPlusVec N =
        (-(b η * b (u + (ε : ℂ) - η / 2 + ξ) +
            b (2 * (u + (ε : ℂ))) * b (u + (ε : ℂ) - η / 2 - ξ)) *
          (∏ i, b (-(u + (ε : ℂ)) - t i + η)) *
          (∏ i, b (u + (ε : ℂ) - t i))) • omegaPlusVec N := by
    filter_upwards
      [eventually_b_add_mul_real_ne_zero (2 * u) (by norm_num : (2 : ℝ) ≠ 0)] with ε h2u
    refine doubleDTilde_omegaPlusVec_of_ne_aux η (u + (ε : ℂ)) ξ t ?_
    simpa [show 2 * (u + (ε : ℂ)) = 2 * u + ((2 * ε : ℝ) : ℂ) by push_cast; ring] using h2u
  simpa using eq_of_eventually_realShift hL.continuousAt hR.continuousAt heq

/-! ### Double-Row Transfer Matrix, Eigenvalue, Residue, and Bethe Equations -/

/-- Double-row transfer matrix $t(u, \xi_+, \xi_-) = \mathrm{tr}(K(u + \eta/2, \xi_+) U_-(u))
= b(u + \xi_+ + \eta/2) \mathcal{A}(u) - b(u - \xi_+ + \eta/2) \mathcal{D}(u)$
(`ReflectingBC12.tex`, Section 2.2). -/
@[expose] noncomputable def transferMatrix (η u ξ_plus ξ_minus : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    QuantumOp N :=
  b (u + ξ_plus + η / 2) • doubleA η u ξ_minus t - b (u - ξ_plus + η / 2) • doubleD η u ξ_minus t

private lemma scalar_transfer_shift (η u ξ_plus : ℂ) :
    b (2 * u) * b (u + ξ_plus + η / 2) - b η * b (u - ξ_plus + η / 2) =
      b (2 * u + η) * b (u + ξ_plus - η / 2) := by
  have hη_split : Complex.exp η = Complex.exp (η / 2) ^ 2 := by
    rw [sq, ← Complex.exp_add, add_halves]
  simp only [b_eq_exp_sub, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, neg_add, neg_neg,
    exp_two_mul, hη_split]; field_simp [Complex.exp_ne_zero]; ring

/-- Rewriting the double-row transfer matrix in terms of $\mathcal{A}(u)$ and
$\tilde{\mathcal{D}}(u)$ (`ReflectingBC12.tex`, Section 2.2). -/
theorem transferMatrix_eq_doubleDTilde (η u ξ_plus ξ_minus : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (hb : b (2 * u) ≠ 0) :
    transferMatrix η u ξ_plus ξ_minus t =
      (b (2 * u + η) / b (2 * u) * b (u + ξ_plus - η / 2)) • doubleA η u ξ_minus t -
        (1 / b (2 * u) * b (u - ξ_plus + η / 2)) • doubleDTilde η u ξ_minus t := by
  apply smul_right_injective (QuantumOp N) hb; refine Matrix.ext fun σ σ' ↦ ?_
  simp only [transferMatrix, doubleDTilde_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (doubleA η u ξ_minus t σ σ') * scalar_transfer_shift η u ξ_plus +
    (doubleA η u ξ_minus t σ σ' * b (u + ξ_plus - η / 2)) *
      (mul_div_cancel₀ (b (2 * u + η)) hb).symm +
    (-((b (2 * u) * doubleD η u ξ_minus t σ σ' - b η * doubleA η u ξ_minus t σ σ') *
      b (u - ξ_plus + η / 2))) * (mul_one_div_cancel hb).symm

end Papers.arxiv_1709_07416
