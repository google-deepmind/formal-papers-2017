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

public import Papers.arxiv_1709_07416.VectorAsymptotics

/-!
# Continuity and Moving-Rapidity Dominant Asymptotics of Bethe States

Establishes continuity of the double-row monodromy operators and extends the zero- and
single-divergence dominant asymptotic limits (`VectorAsymptotics.lean`) from fixed rapidities to
convergent families $v(t_{N+1}) \to v_0$ and $c(t_{N+1}) \to c_0$ as
$\mathrm{Re}(t_{N+1}) \to +\infty$, used when connecting finite-$t$ implicit-function Bethe
roots (`BethePersistence.lean`) to inductive completeness (`AsymptoticCompleteness.lean`).

## Main declarations

- `Papers.arxiv_1709_07416.continuous_doubleA`,
  `Papers.arxiv_1709_07416.continuous_doubleB`,
  `Papers.arxiv_1709_07416.continuous_doubleD`: Continuity of the double-row monodromy matrix
  entries in the spectral parameter.
- `Papers.arxiv_1709_07416.allFinite_dominant_term_of_tendsto`: Moving-rapidity dominant limit
  when $v(t_{N+1}) \to v_0$ as $\mathrm{Re}(t_{N+1}) \to +\infty$.
- `Papers.arxiv_1709_07416.singleDivergence_dominant_term_of_tendsto`: Moving-rapidity dominant
  limit when $v(t_{N+1}) \to v_0$ and $c(t_{N+1}) \to c_0$ as $\mathrm{Re}(t_{N+1}) \to +\infty$.
-/

public section

namespace Papers.arxiv_1709_07416

open Matrix Finset Filter Topology

private lemma tensorLastUp_tendsto {N : ℕ} (f : ℂ → SpinChainHilbert N) (L : SpinChainHilbert N)
    (hf : Filter.Tendsto f reAtTop (nhds L)) :
    Filter.Tendsto (fun z ↦ tensorLastUp (f z)) reAtTop (nhds (tensorLastUp L)) := by
  rw [tendsto_pi_nhds]
  intro σ
  simp only [tensorLastUp_apply]
  split_ifs
  · exact tendsto_pi_nhds.mp hf (Fin.init σ)
  · exact tendsto_const_nhds

private lemma tensorLastDown_tendsto {N : ℕ} (f : ℂ → SpinChainHilbert N) (L : SpinChainHilbert N)
    (hf : Filter.Tendsto f reAtTop (nhds L)) :
    Filter.Tendsto (fun z ↦ tensorLastDown (f z)) reAtTop (nhds (tensorLastDown L)) := by
  rw [tendsto_pi_nhds]
  intro σ
  simp only [tensorLastDown_apply]
  split_ifs
  · exact tendsto_pi_nhds.mp hf (Fin.init σ)
  · exact tendsto_const_nhds

private def lastUpSlice {N : ℕ} (ψ : SpinChainHilbert (N + 1)) : SpinChainHilbert N :=
  fun τ ↦ ψ (Fin.snoc τ 0)

private def lastDownSlice {N : ℕ} (ψ : SpinChainHilbert (N + 1)) : SpinChainHilbert N :=
  fun τ ↦ ψ (Fin.snoc τ 1)

private lemma eq_tensorLastUp_add_tensorLastDown {N : ℕ} (ψ : SpinChainHilbert (N + 1)) :
    ψ = tensorLastUp (lastUpSlice ψ) + tensorLastDown (lastDownSlice ψ) := by
  ext σ
  rw [← Fin.snoc_init_self σ]
  rcases Fin.exists_fin_two.mp ⟨σ (Fin.last N), rfl⟩ with h0 | h1
  · simp [h0, lastUpSlice]
  · simp [h1, lastDownSlice]

private lemma lastUpSlice_tensorLastUp {N : ℕ} (ψ : SpinChainHilbert N) :
    lastUpSlice (tensorLastUp ψ) = ψ := by
  ext τ; simp [lastUpSlice]

private lemma lastUpSlice_tensorLastDown {N : ℕ} (ψ : SpinChainHilbert N) :
    lastUpSlice (tensorLastDown ψ) = 0 := by
  ext τ; simp [lastUpSlice]

private lemma lastDownSlice_tensorLastUp {N : ℕ} (ψ : SpinChainHilbert N) :
    lastDownSlice (tensorLastUp ψ) = 0 := by
  ext τ; simp [lastDownSlice]

private lemma lastDownSlice_tensorLastDown {N : ℕ} (ψ : SpinChainHilbert N) :
    lastDownSlice (tensorLastDown ψ) = ψ := by
  ext τ; simp [lastDownSlice]

private lemma lastUpSlice_smul {N : ℕ} (c : ℂ) (ψ : SpinChainHilbert (N + 1)) :
    lastUpSlice (c • ψ) = c • lastUpSlice ψ := by
  ext τ; simp [lastUpSlice]

private lemma lastDownSlice_smul {N : ℕ} (c : ℂ) (ψ : SpinChainHilbert (N + 1)) :
    lastDownSlice (c • ψ) = c • lastDownSlice ψ := by
  ext τ; simp [lastDownSlice]

private lemma lastUpSlice_sub {N : ℕ} (ψ₁ ψ₂ : SpinChainHilbert (N + 1)) :
    lastUpSlice (ψ₁ - ψ₂) = lastUpSlice ψ₁ - lastUpSlice ψ₂ := by
  ext τ; simp [lastUpSlice]

private lemma lastDownSlice_sub {N : ℕ} (ψ₁ ψ₂ : SpinChainHilbert (N + 1)) :
    lastDownSlice (ψ₁ - ψ₂) = lastDownSlice ψ₁ - lastDownSlice ψ₂ := by
  ext τ; simp [lastDownSlice]

private lemma offShellBetheStatePrefix_map_zero (η ξ : ℂ) {N M : ℕ} (t : Fin N → ℂ)
    (v : Fin M → ℂ) : offShellBetheStatePrefix η ξ t v 0 = 0 := by
  induction M with
  | zero => rfl
  | succ M ih => simp [offShellBetheStatePrefix_succ, ih]

private lemma continuous_rMatrix (η : ℂ) : Continuous (fun x : ℂ ↦ rMatrix η x) := by
  refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
  rcases p with ⟨a1, a2⟩
  rcases q with ⟨c1, c2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases c1 <;> fin_cases c2 <;>
    simp only [rMatrix_def, b_def, Matrix.of_apply, Prod.mk.injEq, Prod.swap_prod_mk,
      and_self, and_true, ↓reduceIte]
  all_goals first
    | exact continuous_const
    | exact Complex.continuous_sinh
    | exact Complex.continuous_sinh.comp (continuous_id.add continuous_const)

private lemma continuous_laxMatrix (η s : ℂ) (N : ℕ) (i : Fin N) :
    Continuous (fun x : ℂ ↦ laxMatrix η x s N i) := by
  refine continuous_pi fun a ↦ continuous_pi fun c ↦
    continuous_pi fun σ ↦ continuous_pi fun σ' ↦ ?_
  simp only [laxMatrix_apply]
  split_ifs
  · exact (((continuous_apply (c, σ' i)).comp
      ((continuous_apply (a, σ i)).comp (continuous_rMatrix η))).comp
      (continuous_sub_right s))
  · exact continuous_const

private lemma continuous_liftInitOpMatrix {N : ℕ} :
    Continuous (fun M : Matrix (Fin 2) (Fin 2) (QuantumOp N) ↦ liftInitOpMatrix M) := by
  refine continuous_pi fun a ↦ continuous_pi fun c ↦
    continuous_pi fun σ ↦ continuous_pi fun σ' ↦ ?_
  simp only [liftInitOpMatrix_apply, liftInitOp_apply]
  split_ifs
  · exact (continuous_apply (Fin.init σ')).comp
      ((continuous_apply (Fin.init σ)).comp
        ((continuous_apply c).comp ((continuous_apply a).comp continuous_id)))
  · exact continuous_const

private lemma continuous_singleRowMonodromy (η : ℂ) :
    {N : ℕ} → (t : Fin N → ℂ) → Continuous (fun x : ℂ ↦ singleRowMonodromy η x t)
  | 0, _ => continuous_const
  | N + 1, t => by
    have ih := continuous_singleRowMonodromy η (Fin.init t)
    have h1 := continuous_laxMatrix η (t (Fin.last N)) (N + 1) (Fin.last N)
    have h2 := continuous_liftInitOpMatrix.comp ih
    change Continuous (fun x : ℂ ↦ laxMatrix η x (t (Fin.last N)) (N + 1) (Fin.last N) *
      liftInitOpMatrix (singleRowMonodromy η x (Fin.init t)))
    exact Continuous.mul h1 h2

private lemma continuous_doubleRowMonodromy (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    Continuous (fun x : ℂ ↦ doubleRowMonodromy η x ξ t) := by
  have hT1 := continuous_singleRowMonodromy η t
  have hT2 := (continuous_singleRowMonodromy η t).comp continuous_neg
  have haux : Continuous (fun x : ℂ ↦ auxTranspose (singleRowMonodromy η (-x) t)) := by
    refine continuous_pi fun a ↦ continuous_pi fun c ↦ ?_
    exact (continuous_apply a).comp ((continuous_apply c).comp hT2)
  have hk : Continuous (fun x : ℂ ↦
      (kMatrix ξ (x - η / 2)).map (algebraMap ℂ (QuantumOp N))) := by
    refine continuous_pi fun a ↦ continuous_pi fun c ↦ ?_
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨c, rfl⟩ with rfl | rfl <;>
      simp only [Matrix.map_apply, Algebra.algebraMap_eq_smul_one,
        kMatrix_apply_zero_zero, kMatrix_apply_zero_one,
        kMatrix_apply_one_zero, kMatrix_apply_one_one, b_def, zero_smul]
    · exact (Complex.continuous_sinh.comp
        ((continuous_sub_right (η / 2)).add continuous_const)).smul continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact ((Complex.continuous_sinh.comp
        ((continuous_sub_right (η / 2)).sub continuous_const)).neg).smul continuous_const
  have hp1 : Continuous (fun x : ℂ ↦
      singleRowMonodromy η x t * (kMatrix ξ (x - η / 2)).map (algebraMap ℂ (QuantumOp N))) :=
    Continuous.mul hT1 hk
  have hp2 : Continuous (fun x : ℂ ↦
      pauliSigma2.map (algebraMap ℂ (QuantumOp N)) *
        auxTranspose (singleRowMonodromy η (-x) t) *
        pauliSigma2.map (algebraMap ℂ (QuantumOp N))) :=
    Continuous.mul (Continuous.mul continuous_const haux) continuous_const
  change Continuous (fun x : ℂ ↦
    singleRowMonodromy η x t * (kMatrix ξ (x - η / 2)).map (algebraMap ℂ (QuantumOp N)) *
      (pauliSigma2.map (algebraMap ℂ (QuantumOp N)) *
        auxTranspose (singleRowMonodromy η (-x) t) *
        pauliSigma2.map (algebraMap ℂ (QuantumOp N))))
  exact Continuous.mul hp1 hp2

/-- Continuity of $x \mapsto \mathcal{A}(x)$ on `QuantumOp N`. -/
theorem continuous_doubleA (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    Continuous (fun x : ℂ ↦ doubleA η x ξ t) :=
  (continuous_apply 0).comp ((continuous_apply 0).comp (continuous_doubleRowMonodromy η ξ t))

/-- Continuity of $x \mapsto \mathcal{B}(x)$ on `QuantumOp N`. -/
theorem continuous_doubleB (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    Continuous (fun x : ℂ ↦ doubleB η x ξ t) :=
  (continuous_apply 1).comp ((continuous_apply 0).comp (continuous_doubleRowMonodromy η ξ t))

/-- Continuity of $x \mapsto \mathcal{D}(x)$ on `QuantumOp N`. -/
theorem continuous_doubleD (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) :
    Continuous (fun x : ℂ ↦ doubleD η x ξ t) :=
  (continuous_apply 1).comp ((continuous_apply 1).comp (continuous_doubleRowMonodromy η ξ t))

private lemma b_pos_scaled_tendsto_of_tendsto {α : ℂ → ℂ} {α₀ : ℂ}
    (hα : Filter.Tendsto α reAtTop (nhds α₀)) :
    Filter.Tendsto (fun z : ℂ ↦ Complex.exp (-z) * b (z + α z))
      reAtTop (nhds ((1 / 2 : ℂ) * Complex.exp α₀)) := by
  have heq : (fun z : ℂ ↦ Complex.exp (-z) * b (z + α z)) =
      fun z : ℂ ↦ (1 / 2 : ℂ) *
        (Complex.exp (α z) - Complex.exp (-2 * z) * Complex.exp (-(α z))) := by
    ext z
    simp only [b_eq_exp_sub]
    have h1 : Complex.exp (-z) * Complex.exp (z + α z) = Complex.exp (α z) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (-z) * Complex.exp (-(z + α z)) =
        Complex.exp (-2 * z) * Complex.exp (-(α z)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    calc Complex.exp (-z) * ((Complex.exp (z + α z) - Complex.exp (-(z + α z))) / 2)
        = (1 / 2 : ℂ) * (Complex.exp (-z) * Complex.exp (z + α z) -
            Complex.exp (-z) * Complex.exp (-(z + α z))) := by ring
      _ = (1 / 2 : ℂ) *
            (Complex.exp (α z) - Complex.exp (-2 * z) * Complex.exp (-(α z))) := by
          rw [h1, h2]
  rw [heq]
  have hexp2 : Filter.Tendsto (fun z : ℂ ↦ Complex.exp (-2 * z)) reAtTop (nhds 0) := by
    have hprod : (fun z : ℂ ↦ Complex.exp (-2 * z)) =
        fun z : ℂ ↦ Complex.exp (-z) * Complex.exp (-z) := by
      ext z; rw [← Complex.exp_add]; congr 1; ring
    rw [hprod]
    simpa using tendsto_exp_neg_reAtTop.mul tendsto_exp_neg_reAtTop
  have hpos : Filter.Tendsto (fun z : ℂ ↦ Complex.exp (α z)) reAtTop (nhds (Complex.exp α₀)) :=
    (Complex.continuous_exp.continuousAt.tendsto).comp hα
  have hneg : Filter.Tendsto (fun z : ℂ ↦ Complex.exp (-(α z)))
      reAtTop (nhds (Complex.exp (-α₀))) :=
    (Complex.continuous_exp.continuousAt.tendsto).comp hα.neg
  have hlim := (tendsto_const_nhds (x := (1 / 2 : ℂ))).mul (hpos.sub (hexp2.mul hneg))
  simpa using hlim

private lemma b_neg_scaled_tendsto_of_tendsto {α : ℂ → ℂ} {α₀ : ℂ}
    (hα : Filter.Tendsto α reAtTop (nhds α₀)) :
    Filter.Tendsto (fun z : ℂ ↦ Complex.exp (-z) * b (-z + α z))
      reAtTop (nhds (-(1 / 2 : ℂ) * Complex.exp (-α₀))) := by
  have heq : (fun z : ℂ ↦ Complex.exp (-z) * b (-z + α z)) =
      fun z : ℂ ↦ -(Complex.exp (-z) * b (z + (-α z))) := by
    ext z
    have h1 : -z + α z = -(z + (-α z)) := by ring
    rw [h1, b_neg, mul_neg]
  rw [heq]
  simpa using (b_pos_scaled_tendsto_of_tendsto hα.neg).neg

private lemma b_two_pos_scaled_tendsto_of_tendsto {α : ℂ → ℂ} {α₀ : ℂ}
    (hα : Filter.Tendsto α reAtTop (nhds α₀)) :
    Filter.Tendsto (fun z : ℂ ↦ Complex.exp (-2 * z) * b (2 * z + α z))
      reAtTop (nhds ((1 / 2 : ℂ) * Complex.exp α₀)) := by
  have heq : (fun z : ℂ ↦ Complex.exp (-2 * z) * b (2 * z + α z)) =
      fun z : ℂ ↦ (1 / 2 : ℂ) *
        (Complex.exp (α z) - Complex.exp (-4 * z) * Complex.exp (-(α z))) := by
    ext z
    simp only [b_eq_exp_sub]
    have h1 : Complex.exp (-2 * z) * Complex.exp (2 * z + α z) = Complex.exp (α z) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (-2 * z) * Complex.exp (-(2 * z + α z)) =
        Complex.exp (-4 * z) * Complex.exp (-(α z)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    calc Complex.exp (-2 * z) *
          ((Complex.exp (2 * z + α z) - Complex.exp (-(2 * z + α z))) / 2)
        = (1 / 2 : ℂ) * (Complex.exp (-2 * z) * Complex.exp (2 * z + α z) -
            Complex.exp (-2 * z) * Complex.exp (-(2 * z + α z))) := by ring
      _ = (1 / 2 : ℂ) *
            (Complex.exp (α z) - Complex.exp (-4 * z) * Complex.exp (-(α z))) := by
          rw [h1, h2]
  rw [heq]
  have hexp4 : Filter.Tendsto (fun z : ℂ ↦ Complex.exp (-4 * z)) reAtTop (nhds 0) := by
    have hprod : (fun z : ℂ ↦ Complex.exp (-4 * z)) =
        fun z : ℂ ↦ (Complex.exp (-z) * Complex.exp (-z)) *
          (Complex.exp (-z) * Complex.exp (-z)) := by
      ext z
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    rw [hprod]
    simpa using (tendsto_exp_neg_reAtTop.mul tendsto_exp_neg_reAtTop).mul
      (tendsto_exp_neg_reAtTop.mul tendsto_exp_neg_reAtTop)
  have hpos : Filter.Tendsto (fun z : ℂ ↦ Complex.exp (α z)) reAtTop (nhds (Complex.exp α₀)) :=
    (Complex.continuous_exp.continuousAt.tendsto).comp hα
  have hneg : Filter.Tendsto (fun z : ℂ ↦ Complex.exp (-(α z)))
      reAtTop (nhds (Complex.exp (-α₀))) :=
    (Complex.continuous_exp.continuousAt.tendsto).comp hα.neg
  have hlim := (tendsto_const_nhds (x := (1 / 2 : ℂ))).mul (hpos.sub (hexp4.mul hneg))
  simpa using hlim

private lemma tendsto_add_reAtTop_of_tendsto {c : ℂ → ℂ} {c₀ : ℂ}
    (hc : Filter.Tendsto c reAtTop (nhds c₀)) :
    Filter.Tendsto (fun z : ℂ ↦ z + c z) reAtTop reAtTop := by
  rw [reAtTop_def, Filter.tendsto_comap_iff, Filter.tendsto_atTop]
  intro r
  have hre : Filter.Tendsto (fun z : ℂ ↦ (c z).re) reAtTop (nhds c₀.re) :=
    (Complex.continuous_re.continuousAt.tendsto).comp hc
  have hc_ge : ∀ᶠ z : ℂ in reAtTop, c₀.re - 1 < (c z).re :=
    hre (Ioi_mem_nhds (by linarith))
  have hz_ge : ∀ᶠ z : ℂ in reAtTop, r - (c₀.re - 1) ≤ z.re := by
    rw [reAtTop_def]
    exact (Filter.tendsto_comap (f := Complex.re)).eventually
      (Filter.eventually_ge_atTop (r - (c₀.re - 1)))
  filter_upwards [hc_ge, hz_ge] with z hcz hz
  simp only [Function.comp_apply, Complex.add_re]
  linarith

private lemma finite_up_coeff_tendsto_of_tendsto (η : ℂ) {u : ℂ → ℂ} {u₀ : ℂ}
    (hu : Filter.Tendsto u reAtTop (nhds u₀)) :
    Filter.Tendsto (fun t_last : ℂ ↦
        -(4 : ℂ) * Complex.exp (-2 * t_last) *
          (b (u t_last - t_last + η) * b (u t_last - η + t_last)))
      reAtTop (nhds (Complex.exp (-2 * η))) := by
  have h1 := b_neg_scaled_tendsto_of_tendsto (hu.add (tendsto_const_nhds (x := η)))
  have h2 := b_pos_scaled_tendsto_of_tendsto (hu.sub (tendsto_const_nhds (x := η)))
  have hmul := h1.mul h2
  have heq : (fun t_last : ℂ ↦
      -(4 : ℂ) * Complex.exp (-2 * t_last) *
        (b (u t_last - t_last + η) * b (u t_last - η + t_last))) =
      fun t_last : ℂ ↦ -(4 : ℂ) *
        ((Complex.exp (-t_last) * b (-t_last + (u t_last + η))) *
          (Complex.exp (-t_last) * b (t_last + (u t_last - η)))) := by
    ext t_last
    have ha1 : u t_last - t_last + η = -t_last + (u t_last + η) := by ring
    have ha2 : u t_last - η + t_last = t_last + (u t_last - η) := by ring
    have hexp : Complex.exp (-2 * t_last) = Complex.exp (-t_last) * Complex.exp (-t_last) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [ha1, ha2, hexp]
    ring
  rw [heq]
  have hlim := (tendsto_const_nhds (x := -(4 : ℂ))).mul hmul
  convert hlim using 1
  have h12 : -(4 : ℂ) *
      (-(1 / 2 : ℂ) * Complex.exp (-(u₀ + η)) * ((1 / 2 : ℂ) * Complex.exp (u₀ - η))) =
      Complex.exp (-(u₀ + η)) * Complex.exp (u₀ - η) := by ring
  rw [h12, ← Complex.exp_add]
  congr 2; ring

private lemma finite_down_coeff_tendsto_of_tendsto {u : ℂ → ℂ} {u₀ : ℂ}
    (hu : Filter.Tendsto u reAtTop (nhds u₀)) :
    Filter.Tendsto (fun t_last : ℂ ↦
        -(4 : ℂ) * Complex.exp (-2 * t_last) * (b (u t_last - t_last) * b (u t_last + t_last)))
      reAtTop (nhds 1) := by
  have h := finite_up_coeff_tendsto_of_tendsto 0 hu
  simpa using h

private lemma finite_cross_coeff_tendsto_of_tendsto (α : ℂ) {β : ℂ → ℂ} {β₀ : ℂ}
    (hβ : Filter.Tendsto β reAtTop (nhds β₀)) :
    Filter.Tendsto (fun t_last : ℂ ↦
        (4 : ℂ) * Complex.exp (-2 * t_last) * (α * b (t_last + β t_last)))
      reAtTop (nhds 0) := by
  have h1 := b_pos_scaled_tendsto_of_tendsto hβ
  have hmul := ((tendsto_const_nhds (x := (4 : ℂ) * α)).mul h1).mul tendsto_exp_neg_reAtTop
  convert hmul using 1
  · ext t_last
    have hexp : Complex.exp (-2 * t_last) = Complex.exp (-t_last) * Complex.exp (-t_last) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  · simp

private lemma allFinite_prefix_tendsto_of_tendsto (η ξ : ℂ) {N M : ℕ} (t : Fin N → ℂ)
    (v : ℂ → Fin M → ℂ) (v₀ : Fin M → ℂ) (hv : Filter.Tendsto v reAtTop (nhds v₀))
    (ψ₀ ψ₁ : ℂ → SpinChainHilbert N) (L₀ L₁ : SpinChainHilbert N)
    (h₀ : Filter.Tendsto ψ₀ reAtTop (nhds L₀)) (h₁ : Filter.Tendsto ψ₁ reAtTop (nhds L₁)) :
    Filter.Tendsto (fun t_last : ℂ ↦
        ((4 : ℂ) ^ M * Complex.exp (-2 * (M : ℂ) * t_last)) •
          offShellBetheStatePrefix η ξ (Fin.snoc t t_last) (v t_last)
            (tensorLastUp (ψ₀ t_last) + tensorLastDown (ψ₁ t_last)))
      reAtTop
      (nhds (Complex.exp (-2 * (M : ℂ) * η) •
        tensorLastUp (offShellBetheStatePrefix η ξ t v₀ L₀) +
        tensorLastDown (offShellBetheStatePrefix η ξ t v₀ L₁))) := by
  induction M generalizing ψ₀ ψ₁ L₀ L₁ with
  | zero =>
    simp only [Nat.cast_zero, pow_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
      one_smul, offShellBetheStatePrefix_zero]
    exact (tensorLastUp_tendsto ψ₀ L₀ h₀).add (tensorLastDown_tendsto ψ₁ L₁ h₁)
  | succ M ih =>
    let v' : ℂ → Fin M → ℂ := fun t_last ↦ Fin.init (v t_last)
    let v₀' : Fin M → ℂ := Fin.init v₀
    let uL : ℂ → ℂ := fun t_last ↦ v t_last (Fin.last M)
    let u₀ : ℂ := v₀ (Fin.last M)
    have hv' : Filter.Tendsto v' reAtTop (nhds v₀') := by
      rw [tendsto_pi_nhds]
      intro i
      exact (tendsto_pi_nhds.mp hv) i.castSucc
    have huL : Filter.Tendsto uL reAtTop (nhds u₀) :=
      (tendsto_pi_nhds.mp hv) (Fin.last M)
    have hB : Filter.Tendsto (fun t_last ↦ doubleB η (uL t_last) ξ t)
        reAtTop (nhds (doubleB η u₀ ξ t)) :=
      ((continuous_doubleB η ξ t).continuousAt.tendsto).comp huL
    have hA : Filter.Tendsto (fun t_last ↦ doubleA η (uL t_last) ξ t)
        reAtTop (nhds (doubleA η u₀ ξ t)) :=
      ((continuous_doubleA η ξ t).continuousAt.tendsto).comp huL
    have hD : Filter.Tendsto (fun t_last ↦ doubleD η (uL t_last) ξ t)
        reAtTop (nhds (doubleD η u₀ ξ t)) :=
      ((continuous_doubleD η ξ t).continuousAt.tendsto).comp huL
    let cUp := fun t_last : ℂ ↦
      -(4 : ℂ) * Complex.exp (-2 * t_last) *
        (b (uL t_last - t_last + η) * b (uL t_last - η + t_last))
    let cDown := fun t_last : ℂ ↦
      -(4 : ℂ) * Complex.exp (-2 * t_last) *
        (b (uL t_last - t_last) * b (uL t_last + t_last))
    let cCross1 := fun t_last : ℂ ↦
      -(4 : ℂ) * Complex.exp (-2 * t_last) * (b η * b (uL t_last - t_last))
    let cCross2 := fun t_last : ℂ ↦
      -(4 : ℂ) * Complex.exp (-2 * t_last) * (b η * b (uL t_last - η + t_last))
    have hcUp : Filter.Tendsto cUp reAtTop (nhds (Complex.exp (-2 * η))) :=
      finite_up_coeff_tendsto_of_tendsto η huL
    have hcDown : Filter.Tendsto cDown reAtTop (nhds 1) :=
      finite_down_coeff_tendsto_of_tendsto huL
    have hcCross1 : Filter.Tendsto cCross1 reAtTop (nhds 0) := by
      have h := finite_cross_coeff_tendsto_of_tendsto (b η) huL.neg
      refine h.congr fun t_last ↦ ?_
      have hb : b (uL t_last - t_last) = -b (t_last + -uL t_last) := by
        rw [show uL t_last - t_last = -(t_last + -uL t_last) by ring, b_neg]
      dsimp only [cCross1]; rw [hb]; ring
    have hcCross2 : Filter.Tendsto cCross2 reAtTop (nhds 0) := by
      have h := finite_cross_coeff_tendsto_of_tendsto (-b η)
        (huL.sub (tendsto_const_nhds (x := η)))
      refine h.congr fun t_last ↦ ?_
      have ha : uL t_last - η + t_last = t_last + (uL t_last - η) := by ring
      dsimp only [cCross2]; rw [ha]; ring
    let ψ₀' : ℂ → SpinChainHilbert N := fun t_last ↦
      cUp t_last • (doubleB η (uL t_last) ξ t *ᵥ ψ₀ t_last)
    let ψ₁' : ℂ → SpinChainHilbert N := fun t_last ↦
      cDown t_last • (doubleB η (uL t_last) ξ t *ᵥ ψ₁ t_last) +
        cCross1 t_last • (doubleA η (uL t_last) ξ t *ᵥ ψ₀ t_last) +
        cCross2 t_last • (doubleD η (uL t_last) ξ t *ᵥ ψ₀ t_last)
    have hψ₀' : Filter.Tendsto ψ₀' reAtTop
        (nhds (Complex.exp (-2 * η) • (doubleB η u₀ ξ t *ᵥ L₀))) :=
      hcUp.smul (tendsto_matrix_mulVec _ _ _ _ hB h₀)
    have hψ₁' : Filter.Tendsto ψ₁' reAtTop (nhds (doubleB η u₀ ξ t *ᵥ L₁)) := by
      have ha := hcDown.smul (tendsto_matrix_mulVec _ _ _ _ hB h₁)
      have hb := hcCross1.smul (tendsto_matrix_mulVec _ _ _ _ hA h₀)
      have hc := hcCross2.smul (tendsto_matrix_mulVec _ _ _ _ hD h₀)
      simpa using (ha.add hb).add hc
    have hcomm_Step : ∀ t_last : ℂ,
        ((4 : ℂ) * Complex.exp (-2 * t_last)) •
          offShellBetheStatePrefix η ξ (Fin.snoc t t_last) (v t_last)
            (tensorLastUp (ψ₀ t_last) + tensorLastDown (ψ₁ t_last)) =
          offShellBetheStatePrefix η ξ (Fin.snoc t t_last) (v' t_last)
            (tensorLastUp (ψ₀' t_last) + tensorLastDown (ψ₁' t_last)) := by
      intro t_last
      conv_lhs => rw [← Fin.snoc_init_self (v t_last), offShellBetheStatePrefix_snoc]
      rw [← offShellBetheStatePrefix_smul]
      congr 1
      rw [Matrix.mulVec_add, doubleB_snoc_tensorLastUp, doubleB_snoc_tensorLastDown,
        tensorLastUp_smul, tensorLastDown_add, tensorLastDown_add,
        tensorLastDown_smul, tensorLastDown_smul, tensorLastDown_smul]
      dsimp only [ψ₀', ψ₁', cUp, cDown, cCross1, cCross2, uL]
      ext σ
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have hIH := ih v' v₀' hv' ψ₀' ψ₁' _ _ hψ₀' hψ₁'
    have hlim_eq :
        Complex.exp (-2 * (M : ℂ) * η) •
            tensorLastUp (offShellBetheStatePrefix η ξ t v₀'
              (Complex.exp (-2 * η) • (doubleB η u₀ ξ t *ᵥ L₀))) +
          tensorLastDown (offShellBetheStatePrefix η ξ t v₀' (doubleB η u₀ ξ t *ᵥ L₁)) =
        Complex.exp (-2 * ((M + 1 : ℕ) : ℂ) * η) •
            tensorLastUp (offShellBetheStatePrefix η ξ t v₀ L₀) +
          tensorLastDown (offShellBetheStatePrefix η ξ t v₀ L₁) := by
      rw [offShellBetheStatePrefix_smul, ← offShellBetheStatePrefix_snoc,
        ← offShellBetheStatePrefix_snoc, Fin.snoc_init_self v₀, tensorLastUp_smul,
        smul_smul, ← Complex.exp_add]
      congr 2; push_cast; ring_nf
    rw [← hlim_eq]
    refine hIH.congr fun t_last ↦ ?_
    have hexpM : (4 : ℂ) ^ (M + 1) * Complex.exp (-2 * ((M + 1 : ℕ) : ℂ) * t_last) =
        ((4 : ℂ) ^ M * Complex.exp (-2 * (M : ℂ) * t_last)) *
          ((4 : ℂ) * Complex.exp (-2 * t_last)) := by
      have he : Complex.exp (-2 * ((M + 1 : ℕ) : ℂ) * t_last) =
          Complex.exp (-2 * (M : ℂ) * t_last) * Complex.exp (-2 * t_last) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [pow_succ, he]; ring
    symm
    rw [hexpM, mul_smul, ← hcomm_Step]

/-- **Moving-Rapidity Dominant Term — All Finite Rapidities**:
When rapidities $v(t_{N+1}) \to v_0$ as $\mathrm{Re}(t_{N+1}) \to +\infty$, the rescaled Bethe
state $4^M e^{-2 M t_{N+1}} \lvert v(t_{N+1}) \rangle$ converges to
$e^{-2 M \eta} (\lvert v_0 \rangle_N \otimes e_+)$. -/
theorem allFinite_dominant_term_of_tendsto (η ξ : ℂ) {N M : ℕ} (t : Fin N → ℂ)
    (v : ℂ → Fin M → ℂ) (v₀ : Fin M → ℂ) (hv : Filter.Tendsto v reAtTop (nhds v₀)) :
    Filter.Tendsto (fun t_last : ℂ ↦
        ((4 : ℂ) ^ M * Complex.exp (-2 * (M : ℂ) * t_last)) •
          offShellBetheState η ξ (Fin.snoc t t_last) (v t_last))
      reAtTop
      (nhds (Complex.exp (-2 * (M : ℂ) * η) • tensorLastUp (offShellBetheState η ξ t v₀))) := by
  have h := allFinite_prefix_tendsto_of_tendsto η ξ t v v₀ hv
    (fun _ ↦ omegaPlusVec N) (fun _ ↦ 0) (omegaPlusVec N) 0
    tendsto_const_nhds tendsto_const_nhds
  simpa only [tensorLastDown_zero, add_zero, tensorLastUp_omegaPlusVec,
    offShellBetheStatePrefix_omegaPlusVec, offShellBetheStatePrefix_map_zero, smul_zero] using h

/-- **Moving-Rapidity Dominant Term — Single Diverging Rapidity**:
When $v(t_{N+1}) \to v_0$ and $c(t_{N+1}) \to c_0$ as $\mathrm{Re}(t_{N+1}) \to +\infty$, the
rescaled Bethe state
$e^{-(2N + 3 + 2M)t_{N+1}} \lvert v_0(t_{N+1}) \cdots v_{M-1}(t_{N+1}), t_{N+1} + c(t_{N+1})
\rangle$ converges to `singleDivergenceCoeff η ξ c₀ N M • tensorLastDown
(offShellBetheState η ξ t v₀)`. -/
theorem singleDivergence_dominant_term_of_tendsto (η ξ : ℂ) {N M : ℕ} (t : Fin N → ℂ)
    (v : ℂ → Fin M → ℂ) (v₀ : Fin M → ℂ) (hv : Filter.Tendsto v reAtTop (nhds v₀))
    (c : ℂ → ℂ) (c₀ : ℂ) (hc : Filter.Tendsto c reAtTop (nhds c₀)) :
    Filter.Tendsto (fun t_last : ℂ ↦
        Complex.exp (-((2 * (N : ℂ) + 3 + 2 * (M : ℂ)) * t_last)) •
          offShellBetheState η ξ (Fin.snoc t t_last)
            (Fin.snoc (v t_last) (t_last + c t_last)))
      reAtTop
      (nhds (singleDivergenceCoeff η ξ c₀ N M •
        tensorLastDown (offShellBetheState η ξ t v₀))) := by
  have hshift := tendsto_add_reAtTop_of_tendsto hc
  have hB := tendsto_matrix_mulVec _ _ _ _
    ((doubleB_tendsto_doubleBInf η ξ t).comp hshift)
    (tendsto_const_nhds (x := omegaPlusVec N))
  have hA := tendsto_matrix_mulVec _ _ _ _
    ((doubleA_tendsto_doubleAInf η ξ t).comp hshift)
    (tendsto_const_nhds (x := omegaPlusVec N))
  have hD := tendsto_matrix_mulVec _ _ _ _
    ((doubleD_tendsto_doubleDInf η ξ t).comp hshift)
    (tendsto_const_nhds (x := omegaPlusVec N))
  have hc_pos : Filter.Tendsto (fun t_last : ℂ ↦ Complex.exp (2 * (N : ℂ) * c t_last))
      reAtTop (nhds (Complex.exp (2 * (N : ℂ) * c₀))) :=
    (Complex.continuous_exp.continuousAt.tendsto).comp (tendsto_const_nhds.mul hc)
  have hc_pos1 : Filter.Tendsto (fun t_last : ℂ ↦ Complex.exp ((2 * (N : ℂ) + 1) * c t_last))
      reAtTop (nhds (Complex.exp ((2 * (N : ℂ) + 1) * c₀))) :=
    (Complex.continuous_exp.continuousAt.tendsto).comp (tendsto_const_nhds.mul hc)
  have hb_cη : Filter.Tendsto (fun t_last : ℂ ↦ b (c t_last + η))
      reAtTop (nhds (b (c₀ + η))) := by
    simp only [b_def]
    exact (Complex.continuous_sinh.continuousAt.tendsto).comp (hc.add tendsto_const_nhds)
  have hb_c : Filter.Tendsto (fun t_last : ℂ ↦ b (c t_last)) reAtTop (nhds (b c₀)) := by
    simp only [b_def]
    exact (Complex.continuous_sinh.continuousAt.tendsto).comp hc
  have hcU : Filter.Tendsto (fun t_last : ℂ ↦
      -(Complex.exp (-2 * t_last) * (b (c t_last + η) * b (2 * t_last + c t_last - η))) *
        Complex.exp (2 * (N : ℂ) * c t_last))
      reAtTop
      (nhds (-(1 / 2 : ℂ) * b (c₀ + η) * Complex.exp ((2 * (N : ℂ) + 1) * c₀ - η))) := by
    have h2 := b_two_pos_scaled_tendsto_of_tendsto (hc.sub (tendsto_const_nhds (x := η)))
    have hlim := ((hb_cη.neg).mul h2).mul hc_pos
    convert hlim using 1
    · ext t_last; rw [add_sub_assoc]; ring
    · have hexp : Complex.exp ((2 * (N : ℂ) + 1) * c₀ - η) =
          Complex.exp (c₀ - η) * Complex.exp (2 * (N : ℂ) * c₀) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring_nf
  have hcD : Filter.Tendsto (fun t_last : ℂ ↦
      -(Complex.exp (-2 * t_last) * (b η * b (2 * t_last + c t_last - η))) *
        Complex.exp ((2 * (N : ℂ) + 1) * c t_last))
      reAtTop (nhds (-(1 / 2 : ℂ) * b η * Complex.exp ((2 * (N : ℂ) + 2) * c₀ - η))) := by
    have h2 := b_two_pos_scaled_tendsto_of_tendsto (hc.sub (tendsto_const_nhds (x := η)))
    have hlim := ((tendsto_const_nhds (x := -b η)).mul h2).mul hc_pos1
    convert hlim using 1
    · ext t_last; rw [add_sub_assoc]; ring
    · have hexp : Complex.exp ((2 * (N : ℂ) + 2) * c₀ - η) =
          Complex.exp (c₀ - η) * Complex.exp ((2 * (N : ℂ) + 1) * c₀) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring_nf
  have hU_slice : Filter.Tendsto (fun t_last : ℂ ↦
      Complex.exp (-((2 * (N : ℂ) + 2) * t_last)) •
        lastUpSlice (doubleB η (t_last + c t_last) ξ (Fin.snoc t t_last) *ᵥ
          omegaPlusVec (N + 1)))
      reAtTop
      (nhds ((-(1 / 2 : ℂ) * b (c₀ + η) * Complex.exp ((2 * (N : ℂ) + 1) * c₀ - η)) •
        (doubleBInf η ξ t *ᵥ omegaPlusVec N))) := by
    refine (hcU.smul hB).congr fun t_last ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← tensorLastUp_omegaPlusVec, doubleB_snoc_tensorLastUp, lastUpSlice_sub, lastUpSlice_sub,
      lastUpSlice_smul, lastUpSlice_smul, lastUpSlice_smul, lastUpSlice_tensorLastUp,
      lastUpSlice_tensorLastDown, lastUpSlice_tensorLastDown, smul_zero, sub_zero, smul_zero,
      sub_zero, Matrix.smul_mulVec, smul_smul, smul_smul]
    congr 1
    have ha1 : t_last + c t_last - t_last + η = c t_last + η := by ring
    have ha2 : t_last + c t_last - η + t_last = 2 * t_last + c t_last - η := by ring
    have he1 : Complex.exp (-((2 * (N : ℂ) + 2) * t_last)) =
        Complex.exp (-2 * t_last) *
          (Complex.exp (2 * (N : ℂ) * c t_last) *
            Complex.exp (-2 * (N : ℂ) * (t_last + c t_last))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [ha1, ha2, he1]; ring
  have hU0 : Filter.Tendsto (fun t_last : ℂ ↦
      ((1 / 4 : ℂ) ^ M * Complex.exp (-((2 * (N : ℂ) + 3) * t_last))) •
        lastUpSlice (doubleB η (t_last + c t_last) ξ (Fin.snoc t t_last) *ᵥ
          omegaPlusVec (N + 1)))
      reAtTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun t_last : ℂ ↦
        ((1 / 4 : ℂ) ^ M * Complex.exp (-t_last)) •
          (Complex.exp (-((2 * (N : ℂ) + 2) * t_last)) •
            lastUpSlice (doubleB η (t_last + c t_last) ξ (Fin.snoc t t_last) *ᵥ
              omegaPlusVec (N + 1))))
        reAtTop (nhds 0) := by
      simpa using ((tendsto_const_nhds (x := (1 / 4 : ℂ) ^ M)).mul tendsto_exp_neg_reAtTop).smul
        hU_slice
    refine hmul.congr fun t_last ↦ ?_
    rw [smul_smul, mul_assoc, ← Complex.exp_add]
    congr 2; ring_nf
  have hD_omega : doubleDInf η ξ t *ᵥ omegaPlusVec N =
      ((-1 : ℂ) ^ (N + 1) * (1 / 2 : ℂ) ^ (2 * N + 1) *
        Complex.exp ((-(N : ℂ) - 1 / 2) * η - ξ)) • omegaPlusVec N := by
    have h := doubleDInf_mulVec_spinBasisVec η ξ t (fun _ ↦ 0)
    simpa [omegaPlusVec_def] using h
  have hexp2_0 : Filter.Tendsto (fun t_last : ℂ ↦ Complex.exp (-2 * t_last)) reAtTop (nhds 0) := by
    have hprod : (fun t_last : ℂ ↦ Complex.exp (-2 * t_last)) =
        fun t_last : ℂ ↦ Complex.exp (-t_last) * Complex.exp (-t_last) := by
      ext t_last; rw [← Complex.exp_add]; congr 1; ring
    rw [hprod]
    simpa using tendsto_exp_neg_reAtTop.mul tendsto_exp_neg_reAtTop
  have hA0 : Filter.Tendsto (fun t_last : ℂ ↦
      (Complex.exp (-2 * t_last) *
          (b η * b (c t_last) * Complex.exp ((2 * (N : ℂ) + 1) * c t_last))) •
        ((Complex.exp (-(2 * (N : ℂ) + 1) * (t_last + c t_last)) •
          doubleA η (t_last + c t_last) ξ t) *ᵥ omegaPlusVec N))
      reAtTop (nhds 0) := by
    have h1 := ((hexp2_0.mul (((tendsto_const_nhds (x := b η)).mul hb_c).mul hc_pos1))).smul hA
    simpa using h1
  have hD_slice : Filter.Tendsto (fun t_last : ℂ ↦
      Complex.exp (-((2 * (N : ℂ) + 3) * t_last)) •
        lastDownSlice (doubleB η (t_last + c t_last) ξ (Fin.snoc t t_last) *ᵥ
          omegaPlusVec (N + 1)))
      reAtTop
      (nhds (singleDivergenceCoeff η ξ c₀ N 0 • omegaPlusVec N)) := by
    have htot := (tendsto_const_nhds (x := (0 : SpinChainHilbert N)).sub hA0).add (hcD.smul hD)
    have hlim_eq :
        0 - 0 + (-(1 / 2 : ℂ) * b η * Complex.exp ((2 * (N : ℂ) + 2) * c₀ - η)) •
          (doubleDInf η ξ t *ᵥ omegaPlusVec N) =
        singleDivergenceCoeff η ξ c₀ N 0 • omegaPlusVec N := by
      rw [hD_omega, smul_smul, sub_self, zero_add]
      congr 1
      rw [singleDivergenceCoeff_def]
      have hpow4 : (1 / 4 : ℂ) ^ (N + 0 + 1) =
          (1 / 2 : ℂ) * (1 / 2 : ℂ) ^ (2 * N + 1) := by
        have h4 : (1 / 4 : ℂ) = (1 / 2 : ℂ) ^ 2 := by norm_num
        rw [add_zero, h4, ← pow_mul, ← pow_succ']
        congr 1
      have hsign : -((-1 : ℂ) ^ (N + 1)) = (-1 : ℂ) ^ N := by rw [pow_succ']; ring
      calc (-(1 / 2 : ℂ) * b η * Complex.exp ((2 * (N : ℂ) + 2) * c₀ - η)) *
            ((-1 : ℂ) ^ (N + 1) * (1 / 2 : ℂ) ^ (2 * N + 1) *
              Complex.exp ((-(N : ℂ) - 1 / 2) * η - ξ))
          = (-((-1 : ℂ) ^ (N + 1))) * ((1 / 2 : ℂ) * (1 / 2 : ℂ) ^ (2 * N + 1)) * b η *
              (Complex.exp ((2 * (N : ℂ) + 2) * c₀ - η) *
                Complex.exp ((-(N : ℂ) - 1 / 2) * η - ξ)) := by ring
        _ = (-1 : ℂ) ^ N * (1 / 4 : ℂ) ^ (N + 0 + 1) * b η *
              Complex.exp ((2 * (N : ℂ) + 2) * c₀ - ((N : ℂ) + 3 / 2) * η - ξ) := by
            rw [hsign, hpow4, ← Complex.exp_add]; congr 2; ring
    rw [← hlim_eq]
    refine htot.congr fun t_last ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← tensorLastUp_omegaPlusVec, doubleB_snoc_tensorLastUp, lastDownSlice_sub,
      lastDownSlice_sub, lastDownSlice_smul, lastDownSlice_smul, lastDownSlice_smul,
      lastDownSlice_tensorLastUp, lastDownSlice_tensorLastDown, lastDownSlice_tensorLastDown,
      smul_zero, smul_sub, smul_sub, smul_zero, Matrix.smul_mulVec, Matrix.smul_mulVec,
      smul_smul, smul_smul, smul_smul, smul_smul]
    have ha1 : t_last + c t_last - t_last = c t_last := by ring
    have ha2 : t_last + c t_last - η + t_last = 2 * t_last + c t_last - η := by ring
    have he2 : Complex.exp (-((2 * (N : ℂ) + 3) * t_last)) =
        Complex.exp (-2 * t_last) *
          (Complex.exp ((2 * (N : ℂ) + 1) * c t_last) *
            Complex.exp (-(2 * (N : ℂ) + 1) * (t_last + c t_last))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have hscA :
        Complex.exp (-2 * t_last) *
            (b η * b (c t_last) * Complex.exp ((2 * (N : ℂ) + 1) * c t_last)) *
            Complex.exp (-(2 * (N : ℂ) + 1) * (t_last + c t_last)) =
        Complex.exp (-2 * t_last) *
            (Complex.exp ((2 * (N : ℂ) + 1) * c t_last) *
              Complex.exp (-(2 * (N : ℂ) + 1) * (t_last + c t_last))) *
            (b η * b (c t_last)) := by ring
    have hscD :
        -(Complex.exp (-2 * t_last) * (b η * b (2 * t_last + c t_last - η))) *
            Complex.exp ((2 * (N : ℂ) + 1) * c t_last) *
            Complex.exp (-(2 * (N : ℂ) + 1) * (t_last + c t_last)) =
        -(Complex.exp (-2 * t_last) *
            (Complex.exp ((2 * (N : ℂ) + 1) * c t_last) *
              Complex.exp (-(2 * (N : ℂ) + 1) * (t_last + c t_last))) *
            (b η * b (2 * t_last + c t_last - η))) := by ring
    rw [ha1, ha2, he2, hscA, hscD, neg_smul, ← sub_eq_add_neg]
  have hD' : Filter.Tendsto (fun t_last : ℂ ↦
      ((1 / 4 : ℂ) ^ M * Complex.exp (-((2 * (N : ℂ) + 3) * t_last))) •
        lastDownSlice (doubleB η (t_last + c t_last) ξ (Fin.snoc t t_last) *ᵥ
          omegaPlusVec (N + 1)))
      reAtTop
      (nhds (((1 / 4 : ℂ) ^ M * singleDivergenceCoeff η ξ c₀ N 0) • omegaPlusVec N)) := by
    have hmul := (tendsto_const_nhds (x := (1 / 4 : ℂ) ^ M)).smul hD_slice
    convert hmul using 1
    · ext t_last; rw [smul_smul]
    · rw [smul_smul]
  have hpref := allFinite_prefix_tendsto_of_tendsto η ξ t v v₀ hv
    (fun t_last ↦
      ((1 / 4 : ℂ) ^ M * Complex.exp (-((2 * (N : ℂ) + 3) * t_last))) •
        lastUpSlice (doubleB η (t_last + c t_last) ξ (Fin.snoc t t_last) *ᵥ
          omegaPlusVec (N + 1)))
    (fun t_last ↦
      ((1 / 4 : ℂ) ^ M * Complex.exp (-((2 * (N : ℂ) + 3) * t_last))) •
        lastDownSlice (doubleB η (t_last + c t_last) ξ (Fin.snoc t t_last) *ᵥ
          omegaPlusVec (N + 1)))
    0 (((1 / 4 : ℂ) ^ M * singleDivergenceCoeff η ξ c₀ N 0) • omegaPlusVec N)
    hU0 hD'
  have hlim_eq :
      Complex.exp (-2 * (M : ℂ) * η) • tensorLastUp (offShellBetheStatePrefix η ξ t v₀ 0) +
        tensorLastDown (offShellBetheStatePrefix η ξ t v₀
          (((1 / 4 : ℂ) ^ M * singleDivergenceCoeff η ξ c₀ N 0) • omegaPlusVec N)) =
      singleDivergenceCoeff η ξ c₀ N M • tensorLastDown (offShellBetheState η ξ t v₀) := by
    rw [offShellBetheStatePrefix_map_zero, tensorLastUp_zero, smul_zero, zero_add,
      offShellBetheStatePrefix_smul, offShellBetheStatePrefix_omegaPlusVec, tensorLastDown_smul]
    congr 1
    rw [singleDivergenceCoeff_def, singleDivergenceCoeff_def]
    rw [show N + M + 1 = M + (N + 0 + 1) by omega, pow_add]
    ring
  rw [← hlim_eq]
  refine hpref.congr fun t_last ↦ ?_
  rw [tensorLastUp_smul, tensorLastDown_smul, ← smul_add,
    ← eq_tensorLastUp_add_tensorLastDown, offShellBetheStatePrefix_smul, smul_smul,
    offShellBetheState_snoc]
  congr 1
  have h4 : (4 : ℂ) ^ M * (1 / 4 : ℂ) ^ M = 1 := by
    rw [← mul_pow]; norm_num
  have hexp : Complex.exp (-((2 * (N : ℂ) + 3 + 2 * (M : ℂ)) * t_last)) =
      Complex.exp (-2 * (M : ℂ) * t_last) * Complex.exp (-((2 * (N : ℂ) + 3) * t_last)) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc (4 : ℂ) ^ M * Complex.exp (-2 * (M : ℂ) * t_last) *
        ((1 / 4 : ℂ) ^ M * Complex.exp (-((2 * (N : ℂ) + 3) * t_last)))
      = ((4 : ℂ) ^ M * (1 / 4 : ℂ) ^ M) *
          (Complex.exp (-2 * (M : ℂ) * t_last) *
            Complex.exp (-((2 * (N : ℂ) + 3) * t_last))) := by ring
    _ = Complex.exp (-((2 * (N : ℂ) + 3 + 2 * (M : ℂ)) * t_last)) := by
        rw [h4, one_mul, ← hexp]

end Papers.arxiv_1709_07416
