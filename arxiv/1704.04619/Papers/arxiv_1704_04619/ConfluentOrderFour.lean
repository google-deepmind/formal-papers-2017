module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Tuzov, "Two-step General Linear
   Methods for Retarded Functional Differential Equations", arXiv:1704.04619,
   https://arxiv.org/abs/1704.04619. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1704_04619.OrderThree

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Order-Four Confluent Conditions and Stage-Perturbation Sequences

Order-$4$ confluent conditions (`TSRKMethod.HasOrderFourCond`), iterated cutoff history basis
functions (`TSRKMethod.doubleCutoffHist`), two-level operator-cancellation lemma
(`TSRKMethod.sum_weight_smul_op_double_cutoffVec_eq_zero`), and the two-term asymptotic
stage-perturbation sequence (`orderFourXi`) used in the proof of repaired Theorem 3.7.

## Main declarations

- `TSRKMethod.HasOrderFourCond`, `TSRKMethod.hasOrderFourCond_def`: repaired order-$4$ algebraic
  conditions combining `HasOrderThreeCond`, $\Gamma_4 = 0$, first-order confluent cancellation
  of $(b_i, \Gamma_{i,3})$ and $(\widetilde{b}_i, \Gamma_{i,3})$, and all four second-order
  confluent double sums for $(b_i, \widetilde{b}_i) \times (a_{ij}, \widetilde{a}_{ij})$ with
  $\Gamma_{j,2}$.
- `TSRKMethod.doubleCutoffHist`, `TSRKMethod.sum_weight_smul_op_double_cutoffVec_eq_zero`:
  iterated cutoff history functions and double-sum operator annihilation.
- `clampedHist`, `orderFourXi`: clamped exact history and stage-perturbation sequence for
  order-$4$ convergence.
-/

@[expose] public section

namespace Papers.arxiv_1704_04619

open Polynomial Asymptotics Filter

lemma continuous_sum_finset_mem {X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {ι : Type*} (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section OrderFourConfluent

variable {s : ℕ}

namespace TSRKMethod

/-- Repaired algebraic conditions for uniform order $4$ (Theorem 3.7):
1. `HasOrderThreeCond` (`HasUniformStageOrderCond 1`, $\Gamma_2 = 0$, $\Gamma_3 = 0$, and both
   first-order confluent conditions for $\Gamma_{i,2}$);
2. $\Gamma_4(\alpha) = 0$ for all $\alpha \in [0, 1]$;
3. First-order confluent conditions for $\Gamma_{i,3}$ with both $b_i$ and $\widetilde{b}_i$;
4. All four second-order confluent double-sum conditions for $(b_i, a_{ij})$,
   $(b_i, \widetilde{a}_{ij})$, $(\widetilde{b}_i, a_{ij})$, and
   $(\widetilde{b}_i, \widetilde{a}_{ij})$ with $\Gamma_{j,2}$. -/
def HasOrderFourCond (M : TSRKMethod s) : Prop :=
  M.HasOrderThreeCond ∧
  (∀ α ∈ Set.Icc (0 : ℝ) 1, (M.gammaPoly 4).eval α = 0) ∧
  (∀ (m : Fin s), ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) (M.c m),
    M.confluentSum1 M.b (fun i ↦ M.gammaStagePoly i.castSucc 3) m α β = 0) ∧
  (∀ (m : Fin s), ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) (M.c m),
    M.confluentSum1 M.bTilde (fun i ↦ M.gammaStagePoly i.castSucc 3) m α β = 0) ∧
  (∀ (m l : Fin s), ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) (M.c m),
    ∀ γ ∈ Set.Icc (0 : ℝ) (M.c l),
      M.confluentSum2 M.b M.a (fun i ↦ M.gammaStagePoly i.castSucc 2) m l α β γ = 0) ∧
  (∀ (m l : Fin s), ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) (M.c m),
    ∀ γ ∈ Set.Icc (0 : ℝ) (M.c l),
      M.confluentSum2 M.b M.aTilde (fun i ↦ M.gammaStagePoly i.castSucc 2) m l α β γ = 0) ∧
  (∀ (m l : Fin s), ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) (M.c m),
    ∀ γ ∈ Set.Icc (0 : ℝ) (M.c l),
      M.confluentSum2 M.bTilde M.a (fun i ↦ M.gammaStagePoly i.castSucc 2) m l α β γ = 0) ∧
  (∀ (m l : Fin s), ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) (M.c m),
    ∀ γ ∈ Set.Icc (0 : ℝ) (M.c l),
      M.confluentSum2 M.bTilde M.aTilde (fun i ↦ M.gammaStagePoly i.castSucc 2) m l α β γ = 0)

lemma hasOrderFourCond_def (M : TSRKMethod s) :
    M.HasOrderFourCond ↔
      M.HasOrderThreeCond ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, (M.gammaPoly 4).eval α = 0) ∧
      (∀ (m : Fin s), ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) (M.c m),
        M.confluentSum1 M.b (fun i ↦ M.gammaStagePoly i.castSucc 3) m α β = 0) ∧
      (∀ (m : Fin s), ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) (M.c m),
        M.confluentSum1 M.bTilde (fun i ↦ M.gammaStagePoly i.castSucc 3) m α β = 0) ∧
      (∀ (m l : Fin s), ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) (M.c m),
        ∀ γ ∈ Set.Icc (0 : ℝ) (M.c l),
          M.confluentSum2 M.b M.a (fun i ↦ M.gammaStagePoly i.castSucc 2) m l α β γ = 0) ∧
      (∀ (m l : Fin s), ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) (M.c m),
        ∀ γ ∈ Set.Icc (0 : ℝ) (M.c l),
          M.confluentSum2 M.b M.aTilde (fun i ↦ M.gammaStagePoly i.castSucc 2) m l α β γ = 0) ∧
      (∀ (m l : Fin s), ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) (M.c m),
        ∀ γ ∈ Set.Icc (0 : ℝ) (M.c l),
          M.confluentSum2 M.bTilde M.a (fun i ↦ M.gammaStagePoly i.castSucc 2) m l α β γ = 0) ∧
      (∀ (m l : Fin s), ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) (M.c m),
        ∀ γ ∈ Set.Icc (0 : ℝ) (M.c l),
          M.confluentSum2 M.bTilde M.aTilde
            (fun i ↦ M.gammaStagePoly i.castSucc 2) m l α β γ = 0) :=
  Iff.rfl

/-- Continuous vector-valued history function $\theta \mapsto \sum_l \mathrm{cutoff}(c, h, A_l)
(\theta) \cdot v_l$ in `HistorySpace r E`. -/
noncomputable def doubleCutoffHist {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : 0 ≤ c) (h : ℝ) (hh : 0 < h) (A : Fin s → Polynomial ℝ)
    (hA0 : ∀ l, (A l).eval 0 = 0) (v : Fin s → E) : HistorySpace r E where
  toFun θ := ∑ l : Fin s, stageCutoffPoly c h (A l) hc hh (hA0 l) θ • v l
  continuous_toFun := continuous_sum_finset_mem Finset.univ fun l _ ↦
    (stageCutoffPoly c h (A l) hc hh (hA0 l)).continuous.smul continuous_const

@[simp, grind =] lemma doubleCutoffHist_apply {r : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) (hc : 0 ≤ c) (h : ℝ) (hh : 0 < h) (A : Fin s → Polynomial ℝ)
    (hA0 : ∀ l, (A l).eval 0 = 0) (v : Fin s → E) (θ : Set.Icc (-r) 0) :
    doubleCutoffHist c hc h hh A hA0 v θ =
      ∑ l : Fin s, stageCutoffPoly c h (A l) hc hh (hA0 l) θ • v l :=
  rfl

lemma norm_doubleCutoffHist_le {r c h : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hc : 0 ≤ c) (hh : 0 < h) (A : Fin s → Polynomial ℝ) (hA0 : ∀ l, (A l).eval 0 = 0)
    (v : Fin s → E) {BA : ℝ} (hBA0 : 0 ≤ BA)
    (hBA : ∀ l, ∀ α ∈ Set.Icc (0 : ℝ) c, |(A l).eval α| ≤ BA)
    {V : ℝ} (hV0 : 0 ≤ V) (hV : ∀ l, ‖v l‖ ≤ V) :
    ‖doubleCutoffHist (r := r) c hc h hh A hA0 v‖ ≤ (s : ℝ) * BA * V := by
  refine norm_historySpace_le _ (mul_nonneg (mul_nonneg (Nat.cast_nonneg s) hBA0) hV0) fun θ ↦ ?_
  rw [doubleCutoffHist_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ l : Fin s, ‖stageCutoffPoly c h (A l) hc hh (hA0 l) θ • v l‖
        ≤ ∑ _l : Fin s, BA * V := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          rw [norm_smul]
          have h1 : ‖stageCutoffPoly (r := r) c h (A l) hc hh (hA0 l) θ‖ ≤ BA :=
            (ContinuousMap.norm_coe_le_norm _ θ).trans
              (norm_stageCutoffPoly_le _ hc hh _ hBA0 (hBA l))
          exact mul_le_mul h1 (hV l) (norm_nonneg _) hBA0
    _ = (s : ℝ) * BA * V := by simp [mul_assoc]

/-- Collapses any second-order weighted double sum $\sum_i w_i \, D_1(c_i)\!\left(\theta \mapsto
\sum_l \mathrm{cutoff}(c_i, h, A_{il})(\theta)\, D_2(c_l)(\mathrm{cutoffVec}(c_l, h, P_l, u))
\right)$ to $0$ whenever $w, A, P$ satisfy the confluent double-sum annihilation condition over
fibers $c_i = c_m^*$, $c_l = c_q^*$. -/
lemma sum_weight_smul_op_double_cutoffVec_eq_zero (M : TSRKMethod s) (hM : M.IsBasicValid)
    {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D1 D2 : ℝ → HistorySpace r E →L[ℝ] E) (h : ℝ) (hh : 0 < h)
    (w : Fin s → ℝ) (A : Fin s → Fin s → Polynomial ℝ) (hA0 : ∀ i l, (A i l).eval 0 = 0)
    (P : Fin s → Polynomial ℝ) (hP0 : ∀ l, (P l).eval 0 = 0) (u : E)
    (hVan : ∀ (m q : Fin s), ∀ β ∈ Set.Icc (0 : ℝ) (M.c m), ∀ γ ∈ Set.Icc (0 : ℝ) (M.c q),
      (∑ i : Fin s, ∑ l : Fin s,
        if M.c i = M.c m ∧ M.c l = M.c q then
          w i * (A i l).eval β * (P l).eval γ
        else 0) = 0) :
    ∑ i : Fin s, w i • D1 (M.c i) (doubleCutoffHist (M.c i) (hM.1 i) h hh (A i) (hA0 i)
      (fun l ↦ D2 (M.c l) (cutoffVec (M.c l) h (P l) (hM.1 l) hh (hP0 l) u))) = 0 := by
  classical
  let vVec : Fin s → E := fun l ↦ D2 (M.c l) (cutoffVec (M.c l) h (P l) (hM.1 l) hh (hP0 l) u)
  have hFib := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin s)))
    (t := Finset.univ.image M.c) (g := M.c)
    (fun i _ ↦ Finset.mem_image_of_mem M.c (Finset.mem_univ i))
    (fun i ↦ w i • D1 (M.c i)
      (doubleCutoffHist (M.c i) (hM.1 i) h hh (A i) (hA0 i) vVec))).symm
  rw [hFib]
  refine Finset.sum_eq_zero fun cVal hcVal ↦ ?_
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hcVal
  have hSame :
      ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ M.c i = M.c m),
        w i • D1 (M.c i) (doubleCutoffHist (r := r) (M.c i) (hM.1 i) h hh (A i) (hA0 i) vVec) =
      D1 (M.c m)
        (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ M.c i = M.c m),
          w i • doubleCutoffHist (r := r) (M.c m) (hM.1 m) h hh (A i) (hA0 i) vVec) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hcm : M.c i = M.c m := (Finset.mem_filter.mp hi).2
    rw [← ContinuousLinearMap.map_smul]
    congr 2
    ext θ
    simp [doubleCutoffHist_apply, stageCutoffPoly_apply, hcm]
  rw [hSame]
  have hArg0 :
      (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ M.c i = M.c m),
        w i • doubleCutoffHist (r := r) (M.c m) (hM.1 m) h hh (A i) (hA0 i) vVec) = 0 := by
    ext θ
    rw [ContinuousMap.coe_sum, Finset.sum_apply]
    change (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ M.c i = M.c m),
      w i • doubleCutoffHist (r := r) (M.c m) (hM.1 m) h hh (A i) (hA0 i) vVec θ) = 0
    by_cases hθ : -M.c m * h ≤ θ.1
    · set β : ℝ := θ.1 / h + M.c m
      have hβ : β ∈ Set.Icc (0 : ℝ) (M.c m) := by
        refine ⟨?_, ?_⟩
        · have : -M.c m ≤ θ.1 / h := (le_div_iff₀ hh).mpr (by linarith)
          dsimp only [β]; linarith
        · have : θ.1 / h ≤ 0 := (div_le_iff₀ hh).mpr (by linarith [θ.2.2])
          dsimp only [β]; linarith
      have hterm :
          ∀ i ∈ Finset.univ.filter (fun i : Fin s ↦ M.c i = M.c m),
            w i • doubleCutoffHist (r := r) (M.c m) (hM.1 m) h hh (A i) (hA0 i) vVec θ =
              ∑ l : Fin s, (w i * (A i l).eval β) • vVec l := fun i _ ↦ by
        rw [doubleCutoffHist_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [stageCutoffPoly_of_ge _ h _ _ hh _ hθ, smul_smul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      have hPull :
          ∑ l : Fin s, ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ M.c i = M.c m),
            (w i * (A i l).eval β) • vVec l =
          ∑ l : Fin s, (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ M.c i = M.c m),
            w i * (A i l).eval β) •
              D2 (M.c l) (cutoffVec (M.c l) h (P l) (hM.1 l) hh (hP0 l) u) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.sum_smul]
      rw [hPull]
      refine M.sum_weight_smul_op_cutoffVec_eq_zero hM D2 h hh P hP0 u _ fun q γ hγ ↦ ?_
      refine Eq.trans ?_ (hVan m q β hβ γ hγ)
      calc
        (∑ l : Fin s,
            if M.c l = M.c q then
              (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ M.c i = M.c m),
                w i * (A i l).eval β) * (P l).eval γ
            else 0)
            = ∑ l : Fin s,
                ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ M.c i = M.c m),
                  if M.c l = M.c q then w i * (A i l).eval β * (P l).eval γ else 0 := by
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                split_ifs
                · rw [Finset.sum_mul]
                · simp
        _ = ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ M.c i = M.c m),
              ∑ l : Fin s,
                if M.c l = M.c q then w i * (A i l).eval β * (P l).eval γ else 0 :=
              Finset.sum_comm
        _ = ∑ i : Fin s, ∑ l : Fin s,
              if M.c i = M.c m ∧ M.c l = M.c q then
                w i * (A i l).eval β * (P l).eval γ
              else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : M.c i = M.c m
            · simp [hi]
            · simp [hi]
    · push Not at hθ
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h0 : doubleCutoffHist (r := r) (M.c m) (hM.1 m) h hh (A i) (hA0 i) vVec θ = 0 := by
        rw [doubleCutoffHist_apply]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [stageCutoffPoly_of_le _ h _ _ hh _ hθ.le, zero_smul]
      rw [h0, smul_zero]
  rw [hArg0, map_zero]

end TSRKMethod

end OrderFourConfluent

section OrderFourPerturbation

variable {s : ℕ}

/-- Clamped history shift $\theta \mapsto y(\max(a, \min(t + \theta, b)))$ in `HistorySpace r E`,
avoiding dependent domain proofs in perturbation constructions. -/
noncomputable def clampedHist {r : ℝ} {E : Type*} [TopologicalSpace E] (y : ℝ → E)
    (a b : ℝ) (hab : a ≤ b) (hyCont : ContinuousOn y (Set.Icc a b)) (t : ℝ) : HistorySpace r E where
  toFun θ := y (max a (min (t + θ.1) b))
  continuous_toFun := hyCont.comp_continuous
    (continuous_const.max ((continuous_const.add continuous_subtype_val).min continuous_const))
    fun _ ↦ ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

lemma clampedHist_apply_eq {r : ℝ} {E : Type*} [TopologicalSpace E] (y : ℝ → E)
    (a b : ℝ) (hab : a ≤ b) (hyCont : ContinuousOn y (Set.Icc a b)) {t : ℝ}
    (θ : Set.Icc (-r) 0) (hLo : a ≤ t + θ.1) (hHi : t + θ.1 ≤ b) :
    clampedHist y a b hab hyCont t θ = y (t + θ.1) := by
  dsimp only [clampedHist, ContinuousMap.coe_mk]
  rw [min_eq_left hHi, max_eq_right hLo]

/-- Fréchet derivative operator $D_{n, c} = f_\varphi(t_n + (c - 1)h, y_{t_n + (c - 1)h})$
evaluated on `clampedHist`. -/
noncomputable def exactFDeriv {r : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → HistorySpace r E → E) (y : ℝ → E) (a b : ℝ) (hab : a ≤ b)
    (hyCont : ContinuousOn y (Set.Icc a b)) (t0 h : ℝ) (k : ℕ) (cVal : ℝ) :
    HistorySpace r E →L[ℝ] E :=
  fderiv ℝ (f (t0 + (k : ℝ) * h + (cVal - 1) * h))
    (clampedHist y a b hab hyCont (t0 + (k : ℝ) * h + (cVal - 1) * h))

/-- Leading quadratic stage perturbation $\xi_2^{[k], j} \in \mathcal{C}$ with $\xi_2^{[0], j} = 0$
and $\xi_2^{[n+1], j} = (-h^2) \cdot \mathrm{cutoffVec}(c_j, h, \Gamma_{j,2}, y''(t_n))$. -/
noncomputable def orderFourXi2 (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ℝ → E) (a b t0 : ℝ) {h : ℝ} (hh : 0 < h) (k : ℕ) (j : Fin s) : HistorySpace r E :=
  match k with
  | 0 => 0
  | n + 1 =>
    (-h ^ 2) • TSRKMethod.cutoffVec (M.c j) h (M.gammaStagePoly j.castSucc 2) (hM.1 j) hh
      (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
      (iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (n : ℝ) * h))

/-- Stage entry at step $k = n + 1$ for a stage index $j : \mathrm{Fin}\ s$. -/
noncomputable def orderFourStageEntry (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → HistorySpace r E → E) (y : ℝ → E) (a b t0 : ℝ) (hab : a ≤ b)
    (hyCont : ContinuousOn y (Set.Icc a b)) {h : ℝ} (hh : 0 < h) (n : ℕ) (j : Fin s)
    (ω : Set.Icc (-r) 0) : E :=
  (-h ^ 2) • TSRKMethod.cutoffVec (M.c j) h (M.gammaStagePoly j.castSucc 2) (hM.1 j) hh
      (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
      (iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (n : ℝ) * h)) ω +
    (-h ^ 3) • TSRKMethod.cutoffVec (M.c j) h (M.gammaStagePoly j.castSucc 3) (hM.1 j) hh
      (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
      (iteratedDerivWithin 3 y (Set.Icc a b) (t0 + (n : ℝ) * h)) ω +
    h • TSRKMethod.doubleCutoffHist (M.c j) (hM.1 j) h hh (M.aTilde j) (hM.2.2.1 j)
      (fun l ↦ exactFDeriv f y a b hab hyCont t0 h n (M.c l)
        (orderFourXi2 M hM y a b t0 hh n l)) ω +
    h • TSRKMethod.doubleCutoffHist (M.c j) (hM.1 j) h hh (M.a j) (hM.2.1 j)
      (fun l ↦ exactFDeriv f y a b hab hyCont t0 h (n + 1) (M.c l)
        (orderFourXi2 M hM y a b t0 hh (n + 1) l)) ω

private lemma continuous_orderFourStageEntry (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → HistorySpace r E → E) (y : ℝ → E) (a b t0 : ℝ) (hab : a ≤ b)
    (hyCont : ContinuousOn y (Set.Icc a b)) {h : ℝ} (hh : 0 < h) (n : ℕ) (j : Fin s) :
    Continuous (orderFourStageEntry M hM f y a b t0 hab hyCont hh n j) := by
  refine (((Continuous.add ?_ ?_).add ?_).add ?_)
  · exact continuous_const.smul (TSRKMethod.cutoffVec _ _ _ _ _ _ _).continuous
  · exact continuous_const.smul (TSRKMethod.cutoffVec _ _ _ _ _ _ _).continuous
  · exact continuous_const.smul (TSRKMethod.doubleCutoffHist _ _ _ _ _ _ _).continuous
  · exact continuous_const.smul (TSRKMethod.doubleCutoffHist _ _ _ _ _ _ _).continuous

/-- Pointwise stage-perturbation vector at step $k = n + 1$ for Theorem 3.7, absorbing
$-\Gamma_{j,2} h^2 y''(t_n)$, $-\Gamma_{j,3} h^3 y'''(t_n)$, and both first-order linearized stage
contributions $h \sum_l \widetilde{a}_{jl} D_{n,l}(\xi_{2}^{[n],l}) +
h \sum_l a_{jl} D_{n+1,l}(\xi_2^{[n+1],l})$. -/
noncomputable def orderFourStageVec (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → HistorySpace r E → E) (y : ℝ → E) (a b t0 : ℝ) (hab : a ≤ b)
    (hyCont : ContinuousOn y (Set.Icc a b)) {h : ℝ} (hh : 0 < h) (n : ℕ)
    (ω : Set.Icc (-r) 0) (idx : Fin (s + 2)) : E :=
  if hi : idx.val < s then
    orderFourStageEntry M hM f y a b t0 hab hyCont hh n ⟨idx.val, hi⟩ ω
  else 0

/-- Continuous auxiliary stage-perturbation sequence $\xi^{[k]} \in \overline{\mathcal{C}}$ for
Theorem 3.7. -/
noncomputable def orderFourXi (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → HistorySpace r E → E) (y : ℝ → E) (a b t0 : ℝ) (hab : a ≤ b)
    (hyCont : ContinuousOn y (Set.Icc a b)) (h : ℝ) (k : ℕ) : StageHistorySpace s r E :=
  if hh : 0 < h then
    match k with
    | 0 => 0
    | n + 1 =>
      { toFun := orderFourStageVec M hM f y a b t0 hab hyCont hh n
        continuous_toFun := by
          rw [continuous_pi_iff]
          intro idx
          dsimp only [orderFourStageVec]
          split_ifs with hi
          · exact continuous_orderFourStageEntry M hM f y a b t0 hab hyCont hh n ⟨idx.val, hi⟩
          · exact continuous_const }
  else 0

lemma orderFourXi_zero (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → HistorySpace r E → E) (y : ℝ → E) (a b t0 : ℝ) (hab : a ≤ b)
    (hyCont : ContinuousOn y (Set.Icc a b)) (h : ℝ) :
    orderFourXi (r := r) M hM f y a b t0 hab hyCont h 0 = 0 := by
  by_cases hh : 0 < h <;> simp [orderFourXi, hh]

lemma orderFourXi_out (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → HistorySpace r E → E) (y : ℝ → E) (a b t0 : ℝ) (hab : a ≤ b)
    (hyCont : ContinuousOn y (Set.Icc a b)) (h : ℝ) (k : ℕ) (ω : Set.Icc (-r) 0) :
    orderFourXi M hM f y a b t0 hab hyCont h k ω (Fin.last s).castSucc = 0 := by
  by_cases hh : 0 < h
  · cases k
    · simp [orderFourXi, hh]
    · simp only [orderFourXi, hh, ↓reduceDIte, ContinuousMap.coe_mk, orderFourStageVec,
        Fin.val_castSucc, Fin.val_last]
      rw [dite_eq_right_of_eq_false (eq_false (by omega))]
  · simp [orderFourXi, hh]

lemma orderFourXi_pt (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → HistorySpace r E → E) (y : ℝ → E) (a b t0 : ℝ) (hab : a ≤ b)
    (hyCont : ContinuousOn y (Set.Icc a b)) (h : ℝ) (k : ℕ) (ω : Set.Icc (-r) 0) :
    orderFourXi M hM f y a b t0 hab hyCont h k ω (Fin.last (s + 1)) = 0 := by
  by_cases hh : 0 < h
  · cases k
    · simp [orderFourXi, hh]
    · simp only [orderFourXi, hh, ↓reduceDIte, ContinuousMap.coe_mk, orderFourStageVec,
        Fin.val_last]
      rw [dite_eq_right_of_eq_false (eq_false (by omega))]
  · simp [orderFourXi, hh]

lemma orderFourXi_apply_castSucc_castSucc (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → HistorySpace r E → E) (y : ℝ → E) (a b t0 : ℝ) (hab : a ≤ b)
    (hyCont : ContinuousOn y (Set.Icc a b)) {h : ℝ} (hh : 0 < h) (n : ℕ)
    (ω : Set.Icc (-r) 0) (j : Fin s) :
    orderFourXi M hM f y a b t0 hab hyCont h (n + 1) ω j.castSucc.castSucc =
      orderFourStageEntry M hM f y a b t0 hab hyCont hh n j ω := by
  simp only [orderFourXi, hh, ↓reduceDIte, ContinuousMap.coe_mk, orderFourStageVec,
    Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta]

lemma orderFourXi_stageComponent_castSucc (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → HistorySpace r E → E) (y : ℝ → E) (a b t0 : ℝ) (hab : a ≤ b)
    (hyCont : ContinuousOn y (Set.Icc a b)) {h : ℝ} (hh : 0 < h) (n : ℕ) (j : Fin s) :
    stageComponent (orderFourXi (r := r) M hM f y a b t0 hab hyCont h (n + 1))
        j.castSucc.castSucc =
      orderFourXi2 M hM y a b t0 hh (n + 1) j +
      (-h ^ 3) • TSRKMethod.cutoffVec (M.c j) h (M.gammaStagePoly j.castSucc 3) (hM.1 j) hh
        (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
        (iteratedDerivWithin 3 y (Set.Icc a b) (t0 + (n : ℝ) * h)) +
      h • TSRKMethod.doubleCutoffHist (M.c j) (hM.1 j) h hh (M.aTilde j) (hM.2.2.1 j)
        (fun l ↦ exactFDeriv f y a b hab hyCont t0 h n (M.c l)
          (orderFourXi2 M hM y a b t0 hh n l)) +
      h • TSRKMethod.doubleCutoffHist (M.c j) (hM.1 j) h hh (M.a j) (hM.2.1 j)
        (fun l ↦ exactFDeriv f y a b hab hyCont t0 h (n + 1) (M.c l)
          (orderFourXi2 M hM y a b t0 hh (n + 1) l)) := by
  ext ω
  rw [stageComponent_apply, orderFourXi_apply_castSucc_castSucc M hM f y a b t0 hab hyCont hh]
  simp only [orderFourStageEntry, ContinuousMap.add_apply, ContinuousMap.smul_apply, orderFourXi2]

lemma norm_orderFourXi2_le (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ℝ → E) (a b t0 : ℝ) {h : ℝ} (hh : 0 < h) (k : ℕ) (j : Fin s)
    {Bg2 K2 : ℝ} (hBg2_0 : 0 ≤ Bg2) (hK2_0 : 0 ≤ K2)
    (hBg2 : ∀ α ∈ Set.Icc (0 : ℝ) (M.c j), |(M.gammaStagePoly j.castSucc 2).eval α| ≤ Bg2)
    (hkMem : k = 0 ∨ ∃ m : ℕ, k = m + 1 ∧ t0 + (m : ℝ) * h ∈ Set.Icc a b)
    (hK2 : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 2 y (Set.Icc a b) z‖ ≤ K2) :
    ‖orderFourXi2 (r := r) M hM y a b t0 hh k j‖ ≤ Bg2 * K2 * h ^ 2 := by
  rcases hkMem with rfl | ⟨m, rfl, hm⟩
  · simp only [orderFourXi2, norm_zero]
    exact mul_nonneg (mul_nonneg hBg2_0 hK2_0) (pow_nonneg hh.le 2)
  · dsimp only [orderFourXi2]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (pow_nonneg hh.le 2)]
    have hCut := TSRKMethod.norm_cutoffVec_le (r := r) (M.gammaStagePoly j.castSucc 2)
      (hM.1 j) hh (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
      (iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (m : ℝ) * h)) hBg2_0 hBg2
    have hY2 : ‖iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (m : ℝ) * h)‖ ≤ K2 :=
      hK2 _ hm
    have h1 : ‖TSRKMethod.cutoffVec (r := r) (M.c j) h (M.gammaStagePoly j.castSucc 2)
        (hM.1 j) hh (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
        (iteratedDerivWithin 2 y (Set.Icc a b) (t0 + (m : ℝ) * h))‖ ≤ Bg2 * K2 :=
      hCut.trans (mul_le_mul_of_nonneg_left hY2 hBg2_0)
    exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg hh.le 2)).trans_eq (by ring)

lemma norm_orderFourXi_sub_xi2_le (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {L : ℝ} (hf : IsRFDELipschitz f L)
    (_hfDiff : ∀ (t : ℝ) (φ : HistorySpace r E), DifferentiableAt ℝ (f t) φ)
    (y : ℝ → E) (a b t0 : ℝ) (hab : a ≤ b) (hyCont : ContinuousOn y (Set.Icc a b))
    {h : ℝ} (hh : 0 < h) (n : ℕ) (j : Fin s)
    {Bg2 Bg3 Ba BaT K2 K3 : ℝ}
    (hBg2_0 : 0 ≤ Bg2) (hBg3_0 : 0 ≤ Bg3) (hBa_0 : 0 ≤ Ba) (hBaT_0 : 0 ≤ BaT)
    (hK2_0 : 0 ≤ K2) (_hK3_0 : 0 ≤ K3)
    (hBg2 : ∀ l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c l),
      |(M.gammaStagePoly l.castSucc 2).eval α| ≤ Bg2)
    (hBg3 : ∀ α ∈ Set.Icc (0 : ℝ) (M.c j), |(M.gammaStagePoly j.castSucc 3).eval α| ≤ Bg3)
    (hBa : ∀ l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c j), |(M.a j l).eval α| ≤ Ba)
    (hBaT : ∀ l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c j), |(M.aTilde j l).eval α| ≤ BaT)
    (hmLo : n = 0 ∨ a ≤ t0 + ((n - 1 : ℕ) : ℝ) * h)
    (hnLo : t0 + (n : ℝ) * h ∈ Set.Icc a b)
    (hK2 : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 2 y (Set.Icc a b) z‖ ≤ K2)
    (hK3 : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 3 y (Set.Icc a b) z‖ ≤ K3) :
    ‖stageComponent (orderFourXi (r := r) M hM f y a b t0 hab hyCont h (n + 1))
        j.castSucc.castSucc - orderFourXi2 (r := r) M hM y a b t0 hh (n + 1) j‖ ≤
      (Bg3 * K3 + (BaT + Ba) * (s : ℝ) * L * (Bg2 * K2)) * h ^ 3 := by
  rw [orderFourXi_stageComponent_castSucc M hM f y a b t0 hab hyCont hh n j]
  have hEq :
      (orderFourXi2 (r := r) M hM y a b t0 hh (n + 1) j +
        (-h ^ 3) • TSRKMethod.cutoffVec (r := r) (M.c j) h (M.gammaStagePoly j.castSucc 3)
          (hM.1 j) hh (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
          (iteratedDerivWithin 3 y (Set.Icc a b) (t0 + (n : ℝ) * h)) +
        h • TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.aTilde j) (hM.2.2.1 j)
          (fun l ↦ exactFDeriv f y a b hab hyCont t0 h n (M.c l)
            (orderFourXi2 (r := r) M hM y a b t0 hh n l)) +
        h • TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.a j) (hM.2.1 j)
          (fun l ↦ exactFDeriv f y a b hab hyCont t0 h (n + 1) (M.c l)
            (orderFourXi2 (r := r) M hM y a b t0 hh (n + 1) l))) -
      orderFourXi2 (r := r) M hM y a b t0 hh (n + 1) j =
      (-h ^ 3) • TSRKMethod.cutoffVec (r := r) (M.c j) h (M.gammaStagePoly j.castSucc 3)
          (hM.1 j) hh (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
          (iteratedDerivWithin 3 y (Set.Icc a b) (t0 + (n : ℝ) * h)) +
        h • TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.aTilde j) (hM.2.2.1 j)
          (fun l ↦ exactFDeriv f y a b hab hyCont t0 h n (M.c l)
            (orderFourXi2 (r := r) M hM y a b t0 hh n l)) +
        h • TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.a j) (hM.2.1 j)
          (fun l ↦ exactFDeriv f y a b hab hyCont t0 h (n + 1) (M.c l)
            (orderFourXi2 (r := r) M hM y a b t0 hh (n + 1) l)) := by
    abel
  rw [hEq]
  have hDFBound : ∀ (t : ℝ) (φ : HistorySpace r E), ‖fderiv ℝ (f t) φ‖ ≤ L := fun t φ ↦ by
    let Lnn : NNReal := ⟨L, hf.1⟩
    have hLnn : (Lnn : ℝ) = L := rfl
    have hLipW : LipschitzWith Lnn (f t) :=
      LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
        simpa only [hLnn, dist_eq_norm] using hf.2 t x₁ x₂
    simpa only [hLnn] using norm_fderiv_le_of_lipschitz ℝ hLipW
  have hPrevXi2 : ∀ l : Fin s,
      ‖exactFDeriv f y a b hab hyCont t0 h n (M.c l)
          (orderFourXi2 (r := r) M hM y a b t0 hh n l)‖ ≤
        L * (Bg2 * K2 * h ^ 2) := fun l ↦ by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have hm : n = 0 ∨ ∃ m : ℕ, n = m + 1 ∧ t0 + (m : ℝ) * h ∈ Set.Icc a b := by
      rcases n with _ | m
      · exact Or.inl rfl
      · refine Or.inr ⟨m, rfl, ?_, ?_⟩
        · rcases hmLo with h0 | hle
          · omega
          · simpa using hle
        · have : (m : ℝ) * h ≤ ((m + 1 : ℕ) : ℝ) * h := by
            refine mul_le_mul_of_nonneg_right ?_ hh.le
            exact_mod_cast Nat.le_succ m
          linarith [hnLo.2]
    exact mul_le_mul (hDFBound _ _)
      (norm_orderFourXi2_le (r := r) M hM y a b t0 hh n l hBg2_0 hK2_0 (hBg2 l) hm hK2)
      (norm_nonneg _) hf.1
  have hCurrXi2 : ∀ l : Fin s,
      ‖exactFDeriv f y a b hab hyCont t0 h (n + 1) (M.c l)
          (orderFourXi2 (r := r) M hM y a b t0 hh (n + 1) l)‖ ≤
        L * (Bg2 * K2 * h ^ 2) := fun l ↦ by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul (hDFBound _ _)
      (norm_orderFourXi2_le (r := r) M hM y a b t0 hh (n + 1) l hBg2_0 hK2_0 (hBg2 l)
        (Or.inr ⟨n, rfl, hnLo⟩) hK2)
      (norm_nonneg _) hf.1
  have hT1 : ‖(-h ^ 3) • TSRKMethod.cutoffVec (r := r) (M.c j) h (M.gammaStagePoly j.castSucc 3)
      (hM.1 j) hh (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
      (iteratedDerivWithin 3 y (Set.Icc a b) (t0 + (n : ℝ) * h))‖ ≤ Bg3 * K3 * h ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (pow_nonneg hh.le 3)]
    have hCut := TSRKMethod.norm_cutoffVec_le (r := r) (M.gammaStagePoly j.castSucc 3)
      (hM.1 j) hh (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
      (iteratedDerivWithin 3 y (Set.Icc a b) (t0 + (n : ℝ) * h)) hBg3_0 hBg3
    have h1 : ‖TSRKMethod.cutoffVec (r := r) (M.c j) h (M.gammaStagePoly j.castSucc 3) (hM.1 j) hh
        (M.gammaStagePoly_eval_zero hM j.castSucc (by omega))
        (iteratedDerivWithin 3 y (Set.Icc a b) (t0 + (n : ℝ) * h))‖ ≤ Bg3 * K3 :=
      hCut.trans (mul_le_mul_of_nonneg_left (hK3 _ hnLo) hBg3_0)
    exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg hh.le 3)).trans_eq (by ring)
  have hT2 : ‖h • TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.aTilde j)
      (hM.2.2.1 j) (fun l ↦ exactFDeriv f y a b hab hyCont t0 h n (M.c l)
        (orderFourXi2 (r := r) M hM y a b t0 hh n l))‖ ≤
      BaT * (s : ℝ) * L * (Bg2 * K2) * h ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    have hD := TSRKMethod.norm_doubleCutoffHist_le (r := r) (hM.1 j) hh (M.aTilde j) (hM.2.2.1 j)
      _ hBaT_0 hBaT (mul_nonneg hf.1 (mul_nonneg (mul_nonneg hBg2_0 hK2_0) (pow_nonneg hh.le 2)))
      hPrevXi2
    exact (mul_le_mul_of_nonneg_left hD hh.le).trans_eq (by ring)
  have hT3 : ‖h • TSRKMethod.doubleCutoffHist (r := r) (M.c j) (hM.1 j) h hh (M.a j)
      (hM.2.1 j) (fun l ↦ exactFDeriv f y a b hab hyCont t0 h (n + 1) (M.c l)
        (orderFourXi2 (r := r) M hM y a b t0 hh (n + 1) l))‖ ≤
      Ba * (s : ℝ) * L * (Bg2 * K2) * h ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    have hD := TSRKMethod.norm_doubleCutoffHist_le (r := r) (hM.1 j) hh (M.a j) (hM.2.1 j)
      _ hBa_0 hBa (mul_nonneg hf.1 (mul_nonneg (mul_nonneg hBg2_0 hK2_0) (pow_nonneg hh.le 2)))
      hCurrXi2
    exact (mul_le_mul_of_nonneg_left hD hh.le).trans_eq (by ring)
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  exact (add_le_add (add_le_add hT1 hT2) hT3).trans_eq (by ring)

lemma norm_orderFourXi_le (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {L : ℝ} (hf : IsRFDELipschitz f L)
    (hfDiff : ∀ (t : ℝ) (φ : HistorySpace r E), DifferentiableAt ℝ (f t) φ)
    (y : ℝ → E) (a b t0 : ℝ) (hab : a ≤ b) (hyCont : ContinuousOn y (Set.Icc a b))
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (k : ℕ) (j : Fin s)
    {Bg2 Bg3 Ba BaT K2 K3 : ℝ}
    (hBg2_0 : 0 ≤ Bg2) (hBg3_0 : 0 ≤ Bg3) (hBa_0 : 0 ≤ Ba) (hBaT_0 : 0 ≤ BaT)
    (hK2_0 : 0 ≤ K2) (hK3_0 : 0 ≤ K3)
    (hBg2 : ∀ l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c l),
      |(M.gammaStagePoly l.castSucc 2).eval α| ≤ Bg2)
    (hBg3 : ∀ l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c l),
      |(M.gammaStagePoly l.castSucc 3).eval α| ≤ Bg3)
    (hBa : ∀ i l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c i), |(M.a i l).eval α| ≤ Ba)
    (hBaT : ∀ i l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c i), |(M.aTilde i l).eval α| ≤ BaT)
    (hkLo : k = 0 ∨ ∃ n : ℕ, k = n + 1 ∧
      (n = 0 ∨ a ≤ t0 + ((n - 1 : ℕ) : ℝ) * h) ∧ t0 + (n : ℝ) * h ∈ Set.Icc a b)
    (hK2 : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 2 y (Set.Icc a b) z‖ ≤ K2)
    (hK3 : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 3 y (Set.Icc a b) z‖ ≤ K3) :
    ‖stageComponent (orderFourXi (r := r) M hM f y a b t0 hab hyCont h k)
        j.castSucc.castSucc‖ ≤
      (Bg2 * K2 + (Bg3 * K3 + (BaT + Ba) * (s : ℝ) * L * (Bg2 * K2))) * h ^ 2 := by
  let B3 : ℝ := Bg3 * K3 + (BaT + Ba) * (s : ℝ) * L * (Bg2 * K2)
  have hB3_0 : 0 ≤ B3 :=
    add_nonneg (mul_nonneg hBg3_0 hK3_0)
      (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg hBaT_0 hBa_0) (Nat.cast_nonneg s)) hf.1)
        (mul_nonneg hBg2_0 hK2_0))
  rcases hkLo with rfl | ⟨n, rfl, hmLo, hnLo⟩
  · rw [orderFourXi_zero]
    have h0 : stageComponent (0 : StageHistorySpace s r E) j.castSucc.castSucc = 0 := by ext; simp
    rw [h0, norm_zero]
    exact mul_nonneg (add_nonneg (mul_nonneg hBg2_0 hK2_0) hB3_0) (pow_nonneg hh.le 2)
  · have hEq : stageComponent (orderFourXi (r := r) M hM f y a b t0 hab hyCont h (n + 1))
        j.castSucc.castSucc =
      orderFourXi2 (r := r) M hM y a b t0 hh (n + 1) j +
      (stageComponent (orderFourXi (r := r) M hM f y a b t0 hab hyCont h (n + 1))
        j.castSucc.castSucc - orderFourXi2 (r := r) M hM y a b t0 hh (n + 1) j) := by
      abel
    rw [hEq]
    have h1 := norm_orderFourXi2_le (r := r) M hM y a b t0 hh (n + 1) j hBg2_0 hK2_0 (hBg2 j)
      (Or.inr ⟨n, rfl, hnLo⟩) hK2
    have h2 := norm_orderFourXi_sub_xi2_le (r := r) M hM hf hfDiff y a b t0 hab hyCont hh n j
      hBg2_0 hBg3_0 hBa_0 hBaT_0 hK2_0 hK3_0 hBg2 (hBg3 j) (hBa j) (hBaT j) hmLo hnLo hK2 hK3
    have h32 : h ^ 3 ≤ h ^ 2 := by
      calc
        h ^ 3 = h * h ^ 2 := by ring
        _ ≤ 1 * h ^ 2 := mul_le_mul_of_nonneg_right hh1 (pow_nonneg hh.le 2)
        _ = h ^ 2 := one_mul _
    have h2' : ‖stageComponent (orderFourXi (r := r) M hM f y a b t0 hab hyCont h (n + 1))
        j.castSucc.castSucc - orderFourXi2 (r := r) M hM y a b t0 hh (n + 1) j‖ ≤ B3 * h ^ 2 :=
      h2.trans (mul_le_mul_of_nonneg_left h32 hB3_0)
    exact (norm_add_le _ _).trans ((add_le_add h1 h2').trans_eq (by ring))

lemma clampedHist_eq_exactStageSeq (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [TopologicalSpace E] (y : ℝ → E) (a b t0 h : ℝ) (hab : a ≤ b)
    (hyCont : ContinuousOn y (Set.Icc a b)) (hh : 0 ≤ h) (k N : ℕ) (hkN : k ≤ N)
    (haLo : a ≤ t0 - r - h) (hbHi : t0 + ((N : ℝ) + M.maxAbsNode) * h ≤ b)
    (hyk : ContinuousOn y (Set.Icc (t0 - r - h) (t0 + ((k : ℝ) + M.maxAbsNode) * h)))
    (j : Fin s) :
    clampedHist (r := r) y a b hab hyCont (t0 + (k : ℝ) * h + (M.c j - 1) * h) =
      stageComponent (exactStageSeq M hM y t0 h hh k hyk) j.castSucc.castSucc := by
  ext θ
  have hkR : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkN
  have hcj0 : 0 ≤ M.c j := hM.1 j
  have hcjM : M.c j ≤ M.maxAbsNode := by
    simpa using (abs_le.mp (M.abs_cExt_le_maxAbsNode j.castSucc)).2
  have hLo : a ≤ t0 + (k : ℝ) * h + (M.c j - 1) * h + θ.1 := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh
    have hcm : 0 ≤ M.c j * h := mul_nonneg hcj0 hh
    nlinarith [θ.2.1]
  have hHi : t0 + (k : ℝ) * h + (M.c j - 1) * h + θ.1 ≤ b := by
    have hStep : ((k : ℝ) + M.c j) * h ≤ ((N : ℝ) + M.maxAbsNode) * h :=
      mul_le_mul_of_nonneg_right (add_le_add hkR hcjM) hh
    nlinarith [θ.2.2]
  rw [clampedHist_apply_eq y a b hab hyCont θ hLo hHi, stageComponent_apply,
    exactStageSeq_apply_castSucc_castSucc]
  congr 1
  ring

lemma norm_orderFourXi_total_le (M : TSRKMethod s) (hM : M.IsBasicValid) {r : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {L : ℝ} (hf : IsRFDELipschitz f L)
    (hfDiff : ∀ (t : ℝ) (φ : HistorySpace r E), DifferentiableAt ℝ (f t) φ)
    (y : ℝ → E) (a b t0 : ℝ) (hab : a ≤ b) (hyCont : ContinuousOn y (Set.Icc a b))
    {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (k : ℕ)
    {Bg2 Bg3 Ba BaT K2 K3 : ℝ}
    (hBg2_0 : 0 ≤ Bg2) (hBg3_0 : 0 ≤ Bg3) (hBa_0 : 0 ≤ Ba) (hBaT_0 : 0 ≤ BaT)
    (hK2_0 : 0 ≤ K2) (hK3_0 : 0 ≤ K3)
    (hBg2 : ∀ l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c l),
      |(M.gammaStagePoly l.castSucc 2).eval α| ≤ Bg2)
    (hBg3 : ∀ l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c l),
      |(M.gammaStagePoly l.castSucc 3).eval α| ≤ Bg3)
    (hBa : ∀ i l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c i), |(M.a i l).eval α| ≤ Ba)
    (hBaT : ∀ i l : Fin s, ∀ α ∈ Set.Icc (0 : ℝ) (M.c i), |(M.aTilde i l).eval α| ≤ BaT)
    (hkLo : k = 0 ∨ ∃ n : ℕ, k = n + 1 ∧
      (n = 0 ∨ a ≤ t0 + ((n - 1 : ℕ) : ℝ) * h) ∧ t0 + (n : ℝ) * h ∈ Set.Icc a b)
    (hK2 : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 2 y (Set.Icc a b) z‖ ≤ K2)
    (hK3 : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 3 y (Set.Icc a b) z‖ ≤ K3) :
    ‖orderFourXi (r := r) M hM f y a b t0 hab hyCont h k‖ ≤
      (Bg2 * K2 + (Bg3 * K3 + (BaT + Ba) * (s : ℝ) * L * (Bg2 * K2))) * h ^ 2 := by
  have hCnn : 0 ≤ (Bg2 * K2 + (Bg3 * K3 + (BaT + Ba) * (s : ℝ) * L * (Bg2 * K2))) * h ^ 2 := by
    refine mul_nonneg (add_nonneg (mul_nonneg hBg2_0 hK2_0) (add_nonneg (mul_nonneg hBg3_0 hK3_0)
      (mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg hBaT_0 hBa_0) (Nat.cast_nonneg s)) hf.1)
        (mul_nonneg hBg2_0 hK2_0)))) (pow_nonneg hh.le 2)
  refine norm_stageHistorySpace_le _ hCnn fun ω idx ↦ ?_
  refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_) idx
  · rw [orderFourXi_pt, norm_zero]; exact hCnn
  · rw [orderFourXi_out, norm_zero]; exact hCnn
  · have hcomp := norm_orderFourXi_le M hM hf hfDiff y a b t0 hab hyCont hh hh1 k j
      hBg2_0 hBg3_0 hBa_0 hBaT_0 hK2_0 hK3_0 hBg2 hBg3 hBa hBaT hkLo hK2 hK3
    have hpt := ContinuousMap.norm_coe_le_norm
      (stageComponent (orderFourXi (r := r) M hM f y a b t0 hab hyCont h k) j.castSucc.castSucc)
      ω
    rw [stageComponent_apply] at hpt
    exact hpt.trans hcomp

end OrderFourPerturbation

end Papers.arxiv_1704_04619
