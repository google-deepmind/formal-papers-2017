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

public import Papers.arxiv_1709_07416.LargeRapidityOperators

/-!
# Full-Vector Dominant Asymptotics of Bethe States

Formalizes the dominant asymptotic limits of off-shell Bethe vectors as
$\mathrm{Re}(t_{N+1}) \to +\infty$ for zero, one, and $d + 1 \ge 2$ diverging rapidities
$t_{N+1} + c_k$ (`ReflectingBC12.tex`, Sections 4.3–4.4, lines 404–434) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1709_07416.allFinite_dominant_term`,
  `Papers.arxiv_1709_07416.allFinite_dominant_term_of_tendsto`: Dominant limit when all
  rapidities stay bounded/convergent as $\mathrm{Re}(t_{N+1}) \to +\infty$.
- `Papers.arxiv_1709_07416.singleDivergenceCoeff`,
  `Papers.arxiv_1709_07416.singleDivergenceCoeff_ne_zero`,
  `Papers.arxiv_1709_07416.singleDivergence_dominant_term`,
  `Papers.arxiv_1709_07416.singleDivergence_dominant_term_of_tendsto`: Dominant limit and
  non-vanishing amplitude when a single rapidity $t_{N+1} + c$ diverges
  (Section 4.3.2).
- `Papers.arxiv_1709_07416.multiDivergenceCoeff`,
  `Papers.arxiv_1709_07416.multiDivergence_dominant_term`: Dominant limit when $d + 1 \ge 2$
  rapidities $t_{N+1} + c_0, \dots, t_{N+1} + c_d$ diverge together.
-/

public section

namespace Papers.arxiv_1709_07416

open Matrix Finset Filter Topology
open scoped Papers.arxiv_1709_07416

/-! ### Full-Vector Dominant Asymptotic Theorems -/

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

private lemma finite_up_coeff_tendsto (η v : ℂ) :
    Filter.Tendsto (fun t_last : ℂ ↦
        -(4 : ℂ) * Complex.exp (-2 * t_last) * (b (v - t_last + η) * b (v - η + t_last)))
      reAtTop (nhds (Complex.exp (-2 * η))) := by
  have h1 := b_neg_scaled_tendsto (v + η)
  have h2 := b_pos_scaled_tendsto (v - η)
  have hmul := h1.mul h2
  have heq : (fun t_last : ℂ ↦
      -(4 : ℂ) * Complex.exp (-2 * t_last) * (b (v - t_last + η) * b (v - η + t_last))) =
      fun t_last : ℂ ↦ -(4 : ℂ) *
        ((Complex.exp (-t_last) * b (-t_last + (v + η))) *
          (Complex.exp (-t_last) * b (t_last + (v - η)))) := by
    ext t_last
    have ha1 : v - t_last + η = -t_last + (v + η) := by ring
    have ha2 : v - η + t_last = t_last + (v - η) := by ring
    have hexp : Complex.exp (-2 * t_last) = Complex.exp (-t_last) * Complex.exp (-t_last) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [ha1, ha2, hexp]
    ring
  rw [heq]
  have hlim := (tendsto_const_nhds (x := -(4 : ℂ))).mul hmul
  convert hlim using 1
  have h12 : -(4 : ℂ) *
      (-(1 / 2 : ℂ) * Complex.exp (-(v + η)) * ((1 / 2 : ℂ) * Complex.exp (v - η))) =
      Complex.exp (-(v + η)) * Complex.exp (v - η) := by ring
  rw [h12, ← Complex.exp_add]
  congr 2; ring

private lemma finite_down_coeff_tendsto (v : ℂ) :
    Filter.Tendsto (fun t_last : ℂ ↦
        -(4 : ℂ) * Complex.exp (-2 * t_last) * (b (v - t_last) * b (v + t_last)))
      reAtTop (nhds 1) := by
  have h := finite_up_coeff_tendsto 0 v
  simpa using h

private lemma finite_cross_coeff_tendsto (α β : ℂ) :
    Filter.Tendsto (fun t_last : ℂ ↦
        (4 : ℂ) * Complex.exp (-2 * t_last) * (α * b (t_last + β)))
      reAtTop (nhds 0) := by
  have h1 := b_pos_scaled_tendsto β
  have hmul := ((tendsto_const_nhds (x := (4 : ℂ) * α)).mul h1).mul tendsto_exp_neg_reAtTop
  convert hmul using 1
  · ext t_last
    have hexp : Complex.exp (-2 * t_last) = Complex.exp (-t_last) * Complex.exp (-t_last) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  · simp

private lemma offShellBetheStatePrefix_map_zero (η ξ : ℂ) {N M : ℕ} (t : Fin N → ℂ)
    (v : Fin M → ℂ) : offShellBetheStatePrefix η ξ t v 0 = 0 := by
  induction M with
  | zero => rfl
  | succ M ih => simp [offShellBetheStatePrefix_succ, ih]

private lemma allFinite_prefix_tendsto (η ξ : ℂ) {N M : ℕ} (t : Fin N → ℂ) (v : Fin M → ℂ)
    (ψ₀ ψ₁ : ℂ → SpinChainHilbert N) (L₀ L₁ : SpinChainHilbert N)
    (h₀ : Filter.Tendsto ψ₀ reAtTop (nhds L₀)) (h₁ : Filter.Tendsto ψ₁ reAtTop (nhds L₁)) :
    Filter.Tendsto (fun t_last : ℂ ↦
        ((4 : ℂ) ^ M * Complex.exp (-2 * (M : ℂ) * t_last)) •
          offShellBetheStatePrefix η ξ (Fin.snoc t t_last) v
            (tensorLastUp (ψ₀ t_last) + tensorLastDown (ψ₁ t_last)))
      reAtTop
      (nhds (Complex.exp (-2 * (M : ℂ) * η) • tensorLastUp (offShellBetheStatePrefix η ξ t v L₀) +
        tensorLastDown (offShellBetheStatePrefix η ξ t v L₁))) := by
  induction M generalizing ψ₀ ψ₁ L₀ L₁ with
  | zero =>
    simp only [Nat.cast_zero, pow_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
      one_smul, offShellBetheStatePrefix_zero]
    exact (tensorLastUp_tendsto ψ₀ L₀ h₀).add (tensorLastDown_tendsto ψ₁ L₁ h₁)
  | succ M ih =>
    let v' := Fin.init v
    let uL := v (Fin.last M)
    let cUp := fun t_last : ℂ ↦
      -(4 : ℂ) * Complex.exp (-2 * t_last) *
        (b (uL - t_last + η) * b (uL - η + t_last))
    let cDown := fun t_last : ℂ ↦
      -(4 : ℂ) * Complex.exp (-2 * t_last) *
        (b (uL - t_last) * b (uL + t_last))
    let cCross1 := fun t_last : ℂ ↦
      -(4 : ℂ) * Complex.exp (-2 * t_last) * (b η * b (uL - t_last))
    let cCross2 := fun t_last : ℂ ↦
      -(4 : ℂ) * Complex.exp (-2 * t_last) * (b η * b (uL - η + t_last))
    have hcUp : Filter.Tendsto cUp reAtTop (nhds (Complex.exp (-2 * η))) :=
      finite_up_coeff_tendsto η uL
    have hcDown : Filter.Tendsto cDown reAtTop (nhds 1) :=
      finite_down_coeff_tendsto uL
    have hcCross1 : Filter.Tendsto cCross1 reAtTop (nhds 0) := by
      have h := finite_cross_coeff_tendsto (b η) (-uL)
      refine h.congr fun t_last ↦ ?_
      have hb : b (uL - t_last) = -b (t_last + -uL) := by
        rw [show uL - t_last = -(t_last + -uL) by ring, b_neg]
      dsimp only [cCross1]; rw [hb]; ring
    have hcCross2 : Filter.Tendsto cCross2 reAtTop (nhds 0) := by
      have h := finite_cross_coeff_tendsto (-b η) (uL - η)
      refine h.congr fun t_last ↦ ?_
      have ha : uL - η + t_last = t_last + (uL - η) := by ring
      dsimp only [cCross2]; rw [ha]; ring
    let ψ₀' : ℂ → SpinChainHilbert N := fun t_last ↦ cUp t_last • (doubleB η uL ξ t *ᵥ ψ₀ t_last)
    let ψ₁' : ℂ → SpinChainHilbert N := fun t_last ↦
      cDown t_last • (doubleB η uL ξ t *ᵥ ψ₁ t_last) +
        cCross1 t_last • (doubleA η uL ξ t *ᵥ ψ₀ t_last) +
        cCross2 t_last • (doubleD η uL ξ t *ᵥ ψ₀ t_last)
    have hψ₀' : Filter.Tendsto ψ₀' reAtTop
        (nhds (Complex.exp (-2 * η) • (doubleB η uL ξ t *ᵥ L₀))) :=
      hcUp.smul (tendsto_matrix_mulVec _ _ _ _ tendsto_const_nhds h₀)
    have hψ₁' : Filter.Tendsto ψ₁' reAtTop (nhds (doubleB η uL ξ t *ᵥ L₁)) := by
      have ha := hcDown.smul (tendsto_matrix_mulVec _ _ _ _
        (tendsto_const_nhds (x := doubleB η uL ξ t)) h₁)
      have hb := hcCross1.smul (tendsto_matrix_mulVec _ _ _ _
        (tendsto_const_nhds (x := doubleA η uL ξ t)) h₀)
      have hc := hcCross2.smul (tendsto_matrix_mulVec _ _ _ _
        (tendsto_const_nhds (x := doubleD η uL ξ t)) h₀)
      simpa using (ha.add hb).add hc
    have hcomm_Step : ∀ t_last : ℂ,
        ((4 : ℂ) * Complex.exp (-2 * t_last)) •
          offShellBetheStatePrefix η ξ (Fin.snoc t t_last) v
            (tensorLastUp (ψ₀ t_last) + tensorLastDown (ψ₁ t_last)) =
          offShellBetheStatePrefix η ξ (Fin.snoc t t_last) v'
            (tensorLastUp (ψ₀' t_last) + tensorLastDown (ψ₁' t_last)) := by
      intro t_last
      conv_lhs => rw [← Fin.snoc_init_self v, offShellBetheStatePrefix_snoc]
      rw [← offShellBetheStatePrefix_smul]
      congr 1
      rw [Matrix.mulVec_add, doubleB_snoc_tensorLastUp, doubleB_snoc_tensorLastDown,
        tensorLastUp_smul, tensorLastDown_add, tensorLastDown_add,
        tensorLastDown_smul, tensorLastDown_smul, tensorLastDown_smul]
      dsimp only [ψ₀', ψ₁', cUp, cDown, cCross1, cCross2, uL]
      ext σ
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have hIH := ih v' ψ₀' ψ₁' _ _ hψ₀' hψ₁'
    have hlim_eq :
        Complex.exp (-2 * (M : ℂ) * η) •
            tensorLastUp (offShellBetheStatePrefix η ξ t v'
              (Complex.exp (-2 * η) • (doubleB η uL ξ t *ᵥ L₀))) +
          tensorLastDown (offShellBetheStatePrefix η ξ t v' (doubleB η uL ξ t *ᵥ L₁)) =
        Complex.exp (-2 * ((M + 1 : ℕ) : ℂ) * η) •
            tensorLastUp (offShellBetheStatePrefix η ξ t v L₀) +
          tensorLastDown (offShellBetheStatePrefix η ξ t v L₁) := by
      rw [offShellBetheStatePrefix_smul, ← offShellBetheStatePrefix_snoc,
        ← offShellBetheStatePrefix_snoc, Fin.snoc_init_self v, tensorLastUp_smul,
        smul_smul, ← Complex.exp_add]
      congr 2; push_cast; ring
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

/-- **Dominant Term — All Finite Rapidities (`ReflectingBC12.tex:404-412`)**:
When all rapidities $v_0, \dots, v_{M-1}$ remain fixed as $\mathrm{Re}(t_{N+1}) \to +\infty$,
all last-site spin-down (`J ≠ univ`) contributions decay as $O(e^{-t_{N+1}})$ and the full
rescaled Bethe vector $4^M e^{-2 M t_{N+1}} \lvert v_0 \cdots v_{M-1} \rangle$ converges to
$e^{-2 M \eta} (\lvert v_0 \cdots v_{M-1} \rangle_{N} \otimes e_+)$. -/
theorem allFinite_dominant_term (η ξ : ℂ) {N M : ℕ} (t : Fin N → ℂ) (v : Fin M → ℂ) :
    Filter.Tendsto (fun t_last : ℂ ↦
        ((4 : ℂ) ^ M * Complex.exp (-2 * (M : ℂ) * t_last)) •
          offShellBetheState η ξ (Fin.snoc t t_last) v)
      reAtTop
      (nhds (Complex.exp (-2 * (M : ℂ) * η) • tensorLastUp (offShellBetheState η ξ t v))) := by
  have h := allFinite_prefix_tendsto η ξ t v
    (fun _ ↦ omegaPlusVec N) (fun _ ↦ 0) (omegaPlusVec N) 0
    tendsto_const_nhds tendsto_const_nhds
  simpa only [tensorLastDown_zero, add_zero, tensorLastUp_omegaPlusVec,
    offShellBetheStatePrefix_omegaPlusVec, offShellBetheStatePrefix_map_zero, smul_zero] using h

/-- Exact scalar amplitude for $d + 1$ diverging rapidities
$t_{N+1} + c_0, \dots, t_{N+1} + c_d$. -/
@[expose] noncomputable def multiDivergenceCoeff (η ξ : ℂ) {d : ℕ} (c : Fin (d + 1) → ℂ)
    (N M : ℕ) : ℂ :=
  (1 / 4 : ℂ) ^ M * ∑ s : Fin (d + 1),
    (∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ s < j),
      -(1 / 2 : ℂ) * b (c j + η) * Complex.exp ((2 * (N : ℂ) + 1) * c j - η)) *
    (-(1 / 2 : ℂ) * b η * Complex.exp ((2 * (N : ℂ) + 2) * c s - η) *
      (-1 : ℂ) ^ (N + 1) * (1 / 2 : ℂ) ^ (2 * N + 1) *
      Complex.exp ((2 * ((d - s.1 : ℕ) : ℂ) - (N : ℂ) - 1 / 2) * η - ξ)) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j < s),
      -(1 / 2 : ℂ) * b (c j) * Complex.exp ((2 * (N : ℂ) + 1) * c j))

private lemma doubleBInf_maps_magnonSector (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ)
    (σ : Fin N → Fin 2) (τ : Fin N → Fin 2) (h : doubleBInf η ξ t τ σ ≠ 0) :
    magnonCount τ = magnonCount σ + 1 := by
  have hlim := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (doubleB_tendsto_doubleBInf η ξ t) τ) σ)
  obtain ⟨x, hx⟩ := (hlim.eventually_ne h).exists
  exact doubleB_support_magnonCount η x ξ t (right_ne_zero_of_mul hx)

private lemma doubleDInf_doubleBInf_pow_omegaPlusVec (η ξ : ℂ) {N : ℕ} (t : Fin N → ℂ) (k : ℕ) :
    doubleDInf η ξ t *ᵥ ((doubleBInf η ξ t ^ k) *ᵥ omegaPlusVec N) =
      ((-1 : ℂ) ^ (N + 1) * (1 / 2 : ℂ) ^ (2 * N + 1) *
        Complex.exp ((2 * (k : ℂ) - (N : ℂ) - 1 / 2) * η - ξ)) •
        ((doubleBInf η ξ t ^ k) *ᵥ omegaPlusVec N) := by
  have hsupp : ∀ (k : ℕ) (τ : Fin N → Fin 2),
      ((doubleBInf η ξ t ^ k) *ᵥ omegaPlusVec N) τ ≠ 0 → magnonCount τ = k := by
    intro k
    induction k with
    | zero =>
      intro τ hτ
      simp only [pow_zero, Matrix.one_mulVec, omegaPlusVec_def, spinBasisVec_apply,
        ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, Classical.not_not] at hτ
      subst hτ; exact magnonCount_zero N
    | succ k ih =>
      intro τ hτ
      rw [pow_succ', ← Matrix.mulVec_mulVec] at hτ
      simp only [Matrix.mulVec, dotProduct] at hτ
      obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hτ
      rw [doubleBInf_maps_magnonSector η ξ t σ τ (left_ne_zero_of_mul hσ),
        ih σ (right_ne_zero_of_mul hσ)]
  have hexp : ((doubleBInf η ξ t ^ k) *ᵥ omegaPlusVec N) =
      ∑ τ : Fin N → Fin 2,
        (((doubleBInf η ξ t ^ k) *ᵥ omegaPlusVec N) τ) • spinBasisVec τ := by
    ext ρ; simp [spinBasisVec_apply]
  rw [hexp]
  have hmulVec_sum : ∀ (s : Finset (Fin N → Fin 2)) (f : (Fin N → Fin 2) → SpinChainHilbert N),
      doubleDInf η ξ t *ᵥ ∑ τ ∈ s, f τ = ∑ τ ∈ s, doubleDInf η ξ t *ᵥ f τ := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, Matrix.mulVec_add, ih]
  rw [hmulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  by_cases hτ : ((doubleBInf η ξ t ^ k) *ᵥ omegaPlusVec N) τ = 0
  · simp [hτ]
  · rw [Matrix.mulVec_smul, doubleDInf_mulVec_spinBasisVec, hsupp k τ hτ, smul_smul, smul_smul]
    congr 1; ring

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

private lemma lastUpSlice_add {N : ℕ} (ψ₁ ψ₂ : SpinChainHilbert (N + 1)) :
    lastUpSlice (ψ₁ + ψ₂) = lastUpSlice ψ₁ + lastUpSlice ψ₂ := by
  ext τ; simp [lastUpSlice]

private lemma lastUpSlice_sub {N : ℕ} (ψ₁ ψ₂ : SpinChainHilbert (N + 1)) :
    lastUpSlice (ψ₁ - ψ₂) = lastUpSlice ψ₁ - lastUpSlice ψ₂ := by
  ext τ; simp [lastUpSlice]

private lemma lastDownSlice_add {N : ℕ} (ψ₁ ψ₂ : SpinChainHilbert (N + 1)) :
    lastDownSlice (ψ₁ + ψ₂) = lastDownSlice ψ₁ + lastDownSlice ψ₂ := by
  ext τ; simp [lastDownSlice]

private lemma lastDownSlice_sub {N : ℕ} (ψ₁ ψ₂ : SpinChainHilbert (N + 1)) :
    lastDownSlice (ψ₁ - ψ₂) = lastDownSlice ψ₁ - lastDownSlice ψ₂ := by
  ext τ; simp [lastDownSlice]

private lemma multiDivergence_slices_tendsto (η ξ : ℂ) {N d : ℕ} (t : Fin N → ℂ)
    (c : Fin (d + 1) → ℂ) :
    Filter.Tendsto (fun t_last : ℂ ↦
        Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2)) * t_last)) •
          lastUpSlice (offShellBetheState η ξ (Fin.snoc t t_last)
            (fun k : Fin (d + 1) ↦ t_last + c k)))
      reAtTop
      (nhds ((∏ j : Fin (d + 1),
          -(1 / 2 : ℂ) * b (c j + η) * Complex.exp ((2 * (N : ℂ) + 1) * c j - η)) •
        ((doubleBInf η ξ t ^ (d + 1)) *ᵥ omegaPlusVec N))) ∧
    Filter.Tendsto (fun t_last : ℂ ↦
        Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2) + 1) * t_last)) •
          lastDownSlice (offShellBetheState η ξ (Fin.snoc t t_last)
            (fun k : Fin (d + 1) ↦ t_last + c k)))
      reAtTop
      (nhds (multiDivergenceCoeff η ξ c N 0 •
        ((doubleBInf η ξ t ^ d) *ᵥ omegaPlusVec N))) := by
  have hexp2_0 : Filter.Tendsto (fun t_last : ℂ ↦ Complex.exp (-2 * t_last)) reAtTop (nhds 0) := by
    have : (fun t_last : ℂ ↦ Complex.exp (-2 * t_last)) =
        fun t_last : ℂ ↦ Complex.exp (-t_last) * Complex.exp (-t_last) := by
      ext t_last; rw [← Complex.exp_add]; congr 1; ring
    rw [this]; simpa using tendsto_exp_neg_reAtTop.mul tendsto_exp_neg_reAtTop
  induction d with
  | zero =>
    have hB := tendsto_matrix_mulVec _ _ _ _
      ((doubleB_tendsto_doubleBInf η ξ t).comp (tendsto_shift_reAtTop (c 0)))
      (tendsto_const_nhds (x := omegaPlusVec N))
    have hA := tendsto_matrix_mulVec _ _ _ _
      ((doubleA_tendsto_doubleAInf η ξ t).comp (tendsto_shift_reAtTop (c 0)))
      (tendsto_const_nhds (x := omegaPlusVec N))
    have hD := tendsto_matrix_mulVec _ _ _ _
      ((doubleD_tendsto_doubleDInf η ξ t).comp (tendsto_shift_reAtTop (c 0)))
      (tendsto_const_nhds (x := omegaPlusVec N))
    have hcU : Filter.Tendsto (fun t_last : ℂ ↦
        -(Complex.exp (-2 * t_last) * (b (c 0 + η) * b (2 * t_last + c 0 - η))) *
          Complex.exp (2 * (N : ℂ) * c 0))
        reAtTop
        (nhds (-(1 / 2 : ℂ) * b (c 0 + η) * Complex.exp ((2 * (N : ℂ) + 1) * c 0 - η))) := by
      have h2 := b_two_pos_scaled_tendsto (c 0 - η)
      have hlim := ((tendsto_const_nhds (x := -b (c 0 + η))).mul h2).mul
        (tendsto_const_nhds (x := Complex.exp (2 * (N : ℂ) * c 0)))
      convert hlim using 1
      · ext t_last; rw [add_sub_assoc]; ring
      · have hexp : Complex.exp ((2 * (N : ℂ) + 1) * c 0 - η) =
            Complex.exp (c 0 - η) * Complex.exp (2 * (N : ℂ) * c 0) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [hexp]; ring
    have hcD : Filter.Tendsto (fun t_last : ℂ ↦
        -(Complex.exp (-2 * t_last) * (b η * b (2 * t_last + c 0 - η))) *
          Complex.exp ((2 * (N : ℂ) + 1) * c 0))
        reAtTop (nhds (-(1 / 2 : ℂ) * b η * Complex.exp ((2 * (N : ℂ) + 2) * c 0 - η))) := by
      have h2 := b_two_pos_scaled_tendsto (c 0 - η)
      have hlim := ((tendsto_const_nhds (x := -b η)).mul h2).mul
        (tendsto_const_nhds (x := Complex.exp ((2 * (N : ℂ) + 1) * c 0)))
      convert hlim using 1
      · ext t_last; rw [add_sub_assoc]; ring
      · have hexp : Complex.exp ((2 * (N : ℂ) + 2) * c 0 - η) =
            Complex.exp (c 0 - η) * Complex.exp ((2 * (N : ℂ) + 1) * c 0) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [hexp]; ring
    have hD_omega : doubleDInf η ξ t *ᵥ omegaPlusVec N =
        ((-1 : ℂ) ^ (N + 1) * (1 / 2 : ℂ) ^ (2 * N + 1) *
          Complex.exp ((-(N : ℂ) - 1 / 2) * η - ξ)) • omegaPlusVec N := by
      have h := doubleDInf_mulVec_spinBasisVec η ξ t (fun _ ↦ 0)
      simpa [omegaPlusVec_def] using h
    constructor
    · have hprod1 : (∏ j : Fin (0 + 1),
          -(1 / 2 : ℂ) * b (c j + η) * Complex.exp ((2 * (N : ℂ) + 1) * c j - η)) =
          -(1 / 2 : ℂ) * b (c 0 + η) * Complex.exp ((2 * (N : ℂ) + 1) * c 0 - η) :=
        Fin.prod_univ_one _
      rw [hprod1, pow_one]
      have hU := hcU.smul hB
      refine hU.congr fun t_last ↦ ?_
      dsimp only [Function.comp_apply]
      have hv : (fun k : Fin 1 ↦ t_last + c k) = fun _ : Fin 1 ↦ t_last + c 0 := by
        ext k; fin_cases k; rfl
      rw [hv, offShellBetheState_succ, offShellBetheState_zero, ← tensorLastUp_omegaPlusVec,
        doubleB_snoc_tensorLastUp, lastUpSlice_sub, lastUpSlice_sub, lastUpSlice_smul,
        lastUpSlice_smul, lastUpSlice_smul, lastUpSlice_tensorLastUp, lastUpSlice_tensorLastDown,
        lastUpSlice_tensorLastDown, smul_zero, sub_zero, smul_zero, sub_zero,
        Matrix.smul_mulVec, smul_smul, smul_smul]
      congr 1
      have ha1 : t_last + c 0 - t_last + η = c 0 + η := by ring
      have ha2 : t_last + c 0 - η + t_last = 2 * t_last + c 0 - η := by ring
      have he1 : Complex.exp (-((((0 : ℕ) : ℂ) + 1) * (2 * (N : ℂ) + 2) * t_last)) =
          Complex.exp (-2 * t_last) *
            (Complex.exp (2 * (N : ℂ) * c 0) * Complex.exp (-2 * (N : ℂ) * (t_last + c 0))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [ha1, ha2, he1]; ring
    · have hA0 : Filter.Tendsto (fun t_last : ℂ ↦
          (Complex.exp (-2 * t_last) * ((b η * b (c 0)) * Complex.exp ((2 * (N : ℂ) + 1) * c 0))) •
            ((Complex.exp (-(2 * (N : ℂ) + 1) * (t_last + c 0)) •
              doubleA η (t_last + c 0) ξ t) *ᵥ omegaPlusVec N))
          reAtTop (nhds 0) := by
        have h1 := (hexp2_0.mul_const
          ((b η * b (c 0)) * Complex.exp ((2 * (N : ℂ) + 1) * c 0))).smul hA
        simpa using h1
      have hD3 := hcD.smul hD
      have htot : Filter.Tendsto (fun t_last : ℂ ↦
          0 -
            (Complex.exp (-2 * t_last) *
              ((b η * b (c 0)) * Complex.exp ((2 * (N : ℂ) + 1) * c 0))) •
              ((Complex.exp (-(2 * (N : ℂ) + 1) * (t_last + c 0)) •
                doubleA η (t_last + c 0) ξ t) *ᵥ omegaPlusVec N) +
            (-(Complex.exp (-2 * t_last) * (b η * b (2 * t_last + c 0 - η))) *
              Complex.exp ((2 * (N : ℂ) + 1) * c 0)) •
              ((Complex.exp (-(2 * (N : ℂ) + 1) * (t_last + c 0)) •
                doubleD η (t_last + c 0) ξ t) *ᵥ omegaPlusVec N))
          reAtTop
          (nhds (0 - 0 + (-(1 / 2 : ℂ) * b η * Complex.exp ((2 * (N : ℂ) + 2) * c 0 - η)) •
            (doubleDInf η ξ t *ᵥ omegaPlusVec N))) :=
        (tendsto_const_nhds.sub hA0).add hD3
      have hlim_eq :
          0 - 0 + (-(1 / 2 : ℂ) * b η * Complex.exp ((2 * (N : ℂ) + 2) * c 0 - η)) •
            (doubleDInf η ξ t *ᵥ omegaPlusVec N) =
          multiDivergenceCoeff η ξ c N 0 • ((doubleBInf η ξ t ^ 0) *ᵥ omegaPlusVec N) := by
        rw [hD_omega, pow_zero, Matrix.one_mulVec, smul_smul, sub_self, zero_add]
        congr 1
        dsimp only [multiDivergenceCoeff]
        rw [Fin.sum_univ_one]
        simp only [Fin.val_zero, Nat.sub_self, Nat.cast_zero, pow_zero, one_mul, mul_zero,
          zero_sub]
        have hemp1 : (Finset.univ.filter (fun j : Fin 1 ↦ (0 : Fin 1) < j)) = ∅ := by
          ext j; fin_cases j; simp
        have hemp2 : (Finset.univ.filter (fun j : Fin 1 ↦ j < (0 : Fin 1))) = ∅ := by
          ext j; fin_cases j; simp
        rw [hemp1, hemp2, Finset.prod_empty, Finset.prod_empty, one_mul, mul_one]
        ring
      rw [← hlim_eq]
      refine htot.congr fun t_last ↦ ?_
      have hv : (fun k : Fin 1 ↦ t_last + c k) = fun _ : Fin 1 ↦ t_last + c 0 := by
        ext k; fin_cases k; rfl
      rw [hv, offShellBetheState_succ, offShellBetheState_zero, ← tensorLastUp_omegaPlusVec,
        doubleB_snoc_tensorLastUp, lastDownSlice_sub, lastDownSlice_sub, lastDownSlice_smul,
        lastDownSlice_smul, lastDownSlice_smul, lastDownSlice_tensorLastUp,
        lastDownSlice_tensorLastDown, lastDownSlice_tensorLastDown, smul_zero, smul_sub,
        smul_sub, smul_zero, Matrix.smul_mulVec, Matrix.smul_mulVec, smul_smul, smul_smul,
        smul_smul, smul_smul]
      have ha1 : t_last + c 0 - t_last = c 0 := by ring
      have ha2 : t_last + c 0 - η + t_last = 2 * t_last + c 0 - η := by ring
      have he2 : Complex.exp (-(((((0 : ℕ) : ℂ) + 1) * (2 * (N : ℂ) + 2) + 1) * t_last)) =
          Complex.exp (-2 * t_last) *
            (Complex.exp ((2 * (N : ℂ) + 1) * c 0) *
              Complex.exp (-(2 * (N : ℂ) + 1) * (t_last + c 0))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      have hscA :
          Complex.exp (-2 * t_last) * (b η * b (c 0) * Complex.exp ((2 * (N : ℂ) + 1) * c 0)) *
            Complex.exp (-(2 * (N : ℂ) + 1) * (t_last + c 0)) =
          Complex.exp (-2 * t_last) * (Complex.exp ((2 * (N : ℂ) + 1) * c 0) *
            Complex.exp (-(2 * (N : ℂ) + 1) * (t_last + c 0))) * (b η * b (c 0)) := by ring
      have hscD :
          -(Complex.exp (-2 * t_last) * (b η * b (2 * t_last + c 0 - η))) *
            Complex.exp ((2 * (N : ℂ) + 1) * c 0) *
            Complex.exp (-(2 * (N : ℂ) + 1) * (t_last + c 0)) =
          -(Complex.exp (-2 * t_last) * (Complex.exp ((2 * (N : ℂ) + 1) * c 0) *
            Complex.exp (-(2 * (N : ℂ) + 1) * (t_last + c 0))) *
            (b η * b (2 * t_last + c 0 - η))) := by ring
      rw [ha1, ha2, he2, hscA, hscD, neg_smul, ← sub_eq_add_neg]
  | succ d ih =>
    let c' : Fin (d + 1) → ℂ := Fin.tail c
    obtain ⟨ihU, ihD⟩ := ih c'
    have hB0 := (doubleB_tendsto_doubleBInf η ξ t).comp (tendsto_shift_reAtTop (c 0))
    have hA0 := (doubleA_tendsto_doubleAInf η ξ t).comp (tendsto_shift_reAtTop (c 0))
    have hD0 := (doubleD_tendsto_doubleDInf η ξ t).comp (tendsto_shift_reAtTop (c 0))
    have hcU : Filter.Tendsto (fun t_last : ℂ ↦
        -(Complex.exp (-2 * t_last) * (b (c 0 + η) * b (2 * t_last + c 0 - η))) *
          Complex.exp (2 * (N : ℂ) * c 0))
        reAtTop
        (nhds (-(1 / 2 : ℂ) * b (c 0 + η) * Complex.exp ((2 * (N : ℂ) + 1) * c 0 - η))) := by
      have h2 := b_two_pos_scaled_tendsto (c 0 - η)
      have hlim := ((tendsto_const_nhds (x := -b (c 0 + η))).mul h2).mul
        (tendsto_const_nhds (x := Complex.exp (2 * (N : ℂ) * c 0)))
      convert hlim using 1
      · ext t_last; rw [add_sub_assoc]; ring
      · have hexp : Complex.exp ((2 * (N : ℂ) + 1) * c 0 - η) =
            Complex.exp (c 0 - η) * Complex.exp (2 * (N : ℂ) * c 0) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [hexp]; ring
    have hcDown : Filter.Tendsto (fun t_last : ℂ ↦
        -(Complex.exp (-2 * t_last) * (b (c 0) * b (2 * t_last + c 0))) *
          Complex.exp (2 * (N : ℂ) * c 0))
        reAtTop (nhds (-(1 / 2 : ℂ) * b (c 0) * Complex.exp ((2 * (N : ℂ) + 1) * c 0))) := by
      have h2 := b_two_pos_scaled_tendsto (c 0)
      have hlim := ((tendsto_const_nhds (x := -b (c 0))).mul h2).mul
        (tendsto_const_nhds (x := Complex.exp (2 * (N : ℂ) * c 0)))
      convert hlim using 1
      · ext t_last; ring
      · have hexp : Complex.exp ((2 * (N : ℂ) + 1) * c 0) =
            Complex.exp (c 0) * Complex.exp (2 * (N : ℂ) * c 0) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [hexp]; ring
    have hcD2 : Filter.Tendsto (fun t_last : ℂ ↦
        -(Complex.exp (-2 * t_last) * (b η * b (2 * t_last + c 0 - η))) *
          Complex.exp ((2 * (N : ℂ) + 1) * c 0))
        reAtTop (nhds (-(1 / 2 : ℂ) * b η * Complex.exp ((2 * (N : ℂ) + 2) * c 0 - η))) := by
      have h2 := b_two_pos_scaled_tendsto (c 0 - η)
      have hlim := ((tendsto_const_nhds (x := -b η)).mul h2).mul
        (tendsto_const_nhds (x := Complex.exp ((2 * (N : ℂ) + 1) * c 0)))
      convert hlim using 1
      · ext t_last; rw [add_sub_assoc]; ring
      · have hexp : Complex.exp ((2 * (N : ℂ) + 2) * c 0 - η) =
            Complex.exp (c 0 - η) * Complex.exp ((2 * (N : ℂ) + 1) * c 0) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [hexp]; ring
    constructor
    · have hU := hcU.smul (tendsto_matrix_mulVec _ _ _ _ hB0 ihU)
      have hlimU :
          (-(1 / 2 : ℂ) * b (c 0 + η) * Complex.exp ((2 * (N : ℂ) + 1) * c 0 - η)) •
            (doubleBInf η ξ t *ᵥ
              ((∏ j : Fin (d + 1),
                  -(1 / 2 : ℂ) * b (c' j + η) * Complex.exp ((2 * (N : ℂ) + 1) * c' j - η)) •
                ((doubleBInf η ξ t ^ (d + 1)) *ᵥ omegaPlusVec N))) =
          (∏ j : Fin (d + 1 + 1),
              -(1 / 2 : ℂ) * b (c j + η) * Complex.exp ((2 * (N : ℂ) + 1) * c j - η)) •
            ((doubleBInf η ξ t ^ (d + 1 + 1)) *ᵥ omegaPlusVec N) := by
        rw [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, ← pow_succ']
        nth_rw 2 [Fin.prod_univ_succ]
        simp only [c', Fin.tail, mul_assoc]
      rw [← hlimU]
      refine hU.congr fun t_last ↦ ?_
      have hstep :
          offShellBetheState η ξ (Fin.snoc t t_last) (fun k : Fin (d + 1 + 1) ↦ t_last + c k) =
          doubleB η (t_last + c 0) ξ (Fin.snoc t t_last) *ᵥ
            offShellBetheState η ξ (Fin.snoc t t_last) (fun k : Fin (d + 1) ↦ t_last + c' k) := rfl
      rw [hstep,
        eq_tensorLastUp_add_tensorLastDown (offShellBetheState η ξ (Fin.snoc t t_last)
          (fun k : Fin (d + 1) ↦ t_last + c' k)),
        Matrix.mulVec_add, doubleB_snoc_tensorLastUp, doubleB_snoc_tensorLastDown]
      have ha1 : t_last + c 0 - t_last + η = c 0 + η := by ring
      have ha2 : t_last + c 0 - η + t_last = 2 * t_last + c 0 - η := by ring
      have he1 : Complex.exp (-((((d + 1 : ℕ) : ℂ) + 1) * (2 * (N : ℂ) + 2) * t_last)) =
          Complex.exp (-2 * t_last) *
            (Complex.exp (2 * (N : ℂ) * c 0) * Complex.exp (-2 * (N : ℂ) * (t_last + c 0))) *
            Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2)) * t_last)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [ha1, ha2]
      conv_lhs => rw [← eq_tensorLastUp_add_tensorLastDown]
      ext τ
      simp only [Function.comp_apply, lastUpSlice, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        Matrix.smul_mulVec, Matrix.mulVec_smul, smul_eq_mul, tensorLastUp_apply_zero,
        tensorLastDown_apply_zero]
      rw [he1]; ring
    · have ht_down := hcDown.smul (tendsto_matrix_mulVec _ _ _ _ hB0 ihD)
      have ht_crossA : Filter.Tendsto (fun t_last : ℂ ↦
          (Complex.exp (-2 * t_last) * (-(b η * b (c 0)) * Complex.exp ((2 * (N : ℂ) + 1) * c 0))) •
            ((Complex.exp (-(2 * (N : ℂ) + 1) * (t_last + c 0)) •
              doubleA η (t_last + c 0) ξ t) *ᵥ
              (Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2)) * t_last)) •
                lastUpSlice (offShellBetheState η ξ (Fin.snoc t t_last)
                  (fun k : Fin (d + 1) ↦ t_last + c' k)))))
          reAtTop (nhds 0) := by
        have h1 := (hexp2_0.mul_const
          (-(b η * b (c 0)) * Complex.exp ((2 * (N : ℂ) + 1) * c 0))).smul
          (tendsto_matrix_mulVec _ _ _ _ hA0 ihU)
        simpa using h1
      have ht_crossD := hcD2.smul (tendsto_matrix_mulVec _ _ _ _ hD0 ihU)
      have htot := (ht_down.add ht_crossA).add ht_crossD
      have hlim_eq :
          ((-(1 / 2 : ℂ) * b (c 0) * Complex.exp ((2 * (N : ℂ) + 1) * c 0)) •
              (doubleBInf η ξ t *ᵥ
                (multiDivergenceCoeff η ξ c' N 0 • ((doubleBInf η ξ t ^ d) *ᵥ omegaPlusVec N)))) +
            0 +
            ((-(1 / 2 : ℂ) * b η * Complex.exp ((2 * (N : ℂ) + 2) * c 0 - η)) •
              (doubleDInf η ξ t *ᵥ
                ((∏ j : Fin (d + 1),
                    -(1 / 2 : ℂ) * b (c' j + η) * Complex.exp ((2 * (N : ℂ) + 1) * c' j - η)) •
                  ((doubleBInf η ξ t ^ (d + 1)) *ᵥ omegaPlusVec N)))) =
          multiDivergenceCoeff η ξ c N 0 • ((doubleBInf η ξ t ^ (d + 1)) *ᵥ omegaPlusVec N) := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul, doubleDInf_doubleBInf_pow_omegaPlusVec,
          Matrix.mulVec_mulVec, ← pow_succ', add_zero, smul_smul, smul_smul, smul_smul, ← add_smul]
        congr 1
        dsimp only [multiDivergenceCoeff]
        simp only [pow_zero, one_mul]
        nth_rw 2 [Fin.sum_univ_succ]
        simp only [Fin.val_zero, tsub_zero]
        have hemp0 :
            (Finset.univ.filter (fun j : Fin (d + 1 + 1) ↦ j < (0 : Fin (d + 1 + 1)))) = ∅ := by
          ext j; simp
        have hgt0 :
            (∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1 + 1) ↦ (0 : Fin (d + 1 + 1)) < j),
              -(1 / 2 : ℂ) * b (c j + η) * Complex.exp ((2 * (N : ℂ) + 1) * c j - η)) =
            ∏ j : Fin (d + 1),
              -(1 / 2 : ℂ) * b (c' j + η) * Complex.exp ((2 * (N : ℂ) + 1) * c' j - η) := by
          refine (Finset.prod_bij (M := ℂ) (s := Finset.univ)
            (t := Finset.univ.filter (fun j : Fin (d + 1 + 1) ↦ (0 : Fin (d + 1 + 1)) < j))
            (fun j _ ↦ j.succ) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
          · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos j⟩
          · intro j₁ _ j₂ _ h; exact Fin.succ_inj.mp h
          · intro j hj
            obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr
              (Fin.pos_iff_ne_zero.mp (Finset.mem_filter.mp hj).2)
            exact ⟨j', Finset.mem_univ _, rfl⟩
        rw [hemp0, Finset.prod_empty, mul_one, hgt0, sub_eq_add_neg, add_comm]
        congr 1
        · ring
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hgt_s :
            (∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1 + 1) ↦ s.succ < j),
              -(1 / 2 : ℂ) * b (c j + η) * Complex.exp ((2 * (N : ℂ) + 1) * c j - η)) =
            ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ s < j),
              -(1 / 2 : ℂ) * b (c' j + η) * Complex.exp ((2 * (N : ℂ) + 1) * c' j - η) := by
          refine (Finset.prod_bij (M := ℂ)
            (s := Finset.univ.filter (fun j : Fin (d + 1) ↦ s < j))
            (t := Finset.univ.filter (fun j : Fin (d + 1 + 1) ↦ s.succ < j))
            (fun j _ ↦ j.succ) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
          · intro j hj
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hj).2⟩
          · intro j₁ _ j₂ _ h; exact Fin.succ_inj.mp h
          · intro j hj
            have hpos : j ≠ 0 := by
              intro h0; subst h0; exact Nat.not_lt_zero _ (Finset.mem_filter.mp hj).2
            obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hpos
            exact ⟨j', Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mp (Finset.mem_filter.mp hj).2⟩, rfl⟩
        have hlt_s :
            (∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1 + 1) ↦ j < s.succ),
              -(1 / 2 : ℂ) * b (c j) * Complex.exp ((2 * (N : ℂ) + 1) * c j)) =
            (-(1 / 2 : ℂ) * b (c 0) * Complex.exp ((2 * (N : ℂ) + 1) * c 0)) *
              ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j < s),
                -(1 / 2 : ℂ) * b (c' j) * Complex.exp ((2 * (N : ℂ) + 1) * c' j) := by
          have h0mem : (0 : Fin (d + 1 + 1)) ∈
              Finset.univ.filter (fun j : Fin (d + 1 + 1) ↦ j < s.succ) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos s⟩
          rw [← Finset.mul_prod_erase _ _ h0mem]
          congr 1
          refine (Finset.prod_bij (M := ℂ)
            (s := Finset.univ.filter (fun j : Fin (d + 1) ↦ j < s))
            (t := (Finset.univ.filter (fun j : Fin (d + 1 + 1) ↦ j < s.succ)).erase 0)
            (fun j _ ↦ j.succ) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
          · intro j hj
            exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hj).2⟩⟩
          · intro j₁ _ j₂ _ h; exact Fin.succ_inj.mp h
          · intro j hj
            obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hj).1
            exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Fin.succ_lt_succ_iff.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2⟩, rfl⟩
        rw [hgt_s, hlt_s]
        simp only [Fin.val_succ, Nat.succ_sub_succ_eq_sub, c', Fin.tail]
        ring
      rw [← hlim_eq]
      refine htot.congr fun t_last ↦ ?_
      have hstep :
          offShellBetheState η ξ (Fin.snoc t t_last) (fun k : Fin (d + 1 + 1) ↦ t_last + c k) =
          doubleB η (t_last + c 0) ξ (Fin.snoc t t_last) *ᵥ
            offShellBetheState η ξ (Fin.snoc t t_last) (fun k : Fin (d + 1) ↦ t_last + c' k) := rfl
      conv_rhs =>
        rw [hstep,
          eq_tensorLastUp_add_tensorLastDown (offShellBetheState η ξ (Fin.snoc t t_last)
            (fun k : Fin (d + 1) ↦ t_last + c' k)),
          Matrix.mulVec_add, doubleB_snoc_tensorLastUp, doubleB_snoc_tensorLastDown]
      have ha1 : t_last + c 0 - t_last = c 0 := by ring
      have ha2 : t_last + c 0 - η + t_last = 2 * t_last + c 0 - η := by ring
      have he1 : Complex.exp (-(((((d + 1 : ℕ) : ℂ) + 1) * (2 * (N : ℂ) + 2) + 1) * t_last)) =
          Complex.exp (-2 * t_last) *
            (Complex.exp (2 * (N : ℂ) * c 0) * Complex.exp (-2 * (N : ℂ) * (t_last + c 0))) *
            Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2) + 1) * t_last)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      have heA :
          Complex.exp ((2 * (N : ℂ) + 1) * c 0) *
            (Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2)) * t_last)) *
              Complex.exp (-(2 * (N : ℂ) + 1) * (t_last + c 0))) =
          Complex.exp (2 * (N : ℂ) * c 0) * Complex.exp (-2 * (N : ℂ) * (t_last + c 0)) *
            Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2) + 1) * t_last)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; ring
      rw [ha1, ha2]
      ext τ
      simp only [Function.comp_apply, lastDownSlice, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        Matrix.smul_mulVec, Matrix.mulVec_smul, smul_eq_mul, tensorLastUp_apply_one,
        tensorLastDown_apply_one]
      rw [he1]
      have hsub1 :
          Complex.exp (-2 * t_last) * (-(b η * b (c 0)) * Complex.exp ((2 * (N : ℂ) + 1) * c 0)) *
            (Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2)) * t_last)) *
              (Complex.exp (-(2 * (N : ℂ) + 1) * (t_last + c 0)) *
                (doubleA η (t_last + c 0) ξ t *ᵥ
                    lastUpSlice (offShellBetheState η ξ (Fin.snoc t t_last)
                      (fun k : Fin (d + 1) ↦ t_last + c' k))) τ)) =
          -(Complex.exp (-2 * t_last) *
            (Complex.exp (2 * (N : ℂ) * c 0) * Complex.exp (-2 * (N : ℂ) * (t_last + c 0)) *
              Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2) + 1) * t_last))) *
            (b η * b (c 0) *
              (doubleA η (t_last + c 0) ξ t *ᵥ
                  lastUpSlice (offShellBetheState η ξ (Fin.snoc t t_last)
                    (fun k : Fin (d + 1) ↦ t_last + c' k))) τ)) := by
        rw [← heA]; ring
      have hsub2 :
          -(Complex.exp (-2 * t_last) * (b η * b (2 * t_last + c 0 - η))) *
            Complex.exp ((2 * (N : ℂ) + 1) * c 0) *
            (Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2)) * t_last)) *
              (Complex.exp (-(2 * (N : ℂ) + 1) * (t_last + c 0)) *
                (doubleD η (t_last + c 0) ξ t *ᵥ
                    lastUpSlice (offShellBetheState η ξ (Fin.snoc t t_last)
                      (fun k : Fin (d + 1) ↦ t_last + c' k))) τ)) =
          -(Complex.exp (-2 * t_last) *
            (Complex.exp (2 * (N : ℂ) * c 0) * Complex.exp (-2 * (N : ℂ) * (t_last + c 0)) *
              Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2) + 1) * t_last))) *
            (b η * b (2 * t_last + c 0 - η) *
              (doubleD η (t_last + c 0) ξ t *ᵥ
                  lastUpSlice (offShellBetheState η ξ (Fin.snoc t t_last)
                    (fun k : Fin (d + 1) ↦ t_last + c' k))) τ)) := by
        rw [← heA]; ring
      rw [hsub1, hsub2]
      ring

/-- **Dominant Term — Multiple Diverging Rapidities (`ReflectingBC12.tex:424-434`)**:
When $d + 1 \ge 2$ rapidities $t_{N+1} + c_0, \dots, t_{N+1} + c_d$ diverge with $t_{N+1}$ while
$v_0, \dots, v_{M-1}$ remain fixed as $\mathrm{Re}(t_{N+1}) \to +\infty$, the rescaled Bethe state
$e^{-((d + 1)(2N + 2) + 1 + 2M)t_{N+1}} \lvert v_0 \cdots v_{M-1}, t_{N+1} + c_0, \dots,
t_{N+1} + c_d \rangle$ converges to `multiDivergenceCoeff η ξ c N M • tensorLastDown
(offShellBetheStatePrefix η ξ t v ((doubleBInf η ξ t ^ d) *ᵥ omegaPlusVec N))`. -/
theorem multiDivergence_dominant_term (η ξ : ℂ) {N M d : ℕ} (t : Fin N → ℂ)
    (v : Fin M → ℂ) (c : Fin (d + 1) → ℂ) :
    Filter.Tendsto (fun t_last : ℂ ↦
        Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2) + 1 + 2 * (M : ℂ)) * t_last)) •
          offShellBetheState η ξ (Fin.snoc t t_last)
            (Fin.append v (fun k : Fin (d + 1) ↦ t_last + c k)))
      reAtTop
      (nhds (multiDivergenceCoeff η ξ c N M •
        tensorLastDown (offShellBetheStatePrefix η ξ t v
          ((doubleBInf η ξ t ^ d) *ᵥ omegaPlusVec N)))) := by
  obtain ⟨hU, hD⟩ := multiDivergence_slices_tendsto η ξ t c
  have hU0 : Filter.Tendsto (fun t_last : ℂ ↦
      ((1 / 4 : ℂ) ^ M * Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2) + 1) * t_last))) •
        lastUpSlice (offShellBetheState η ξ (Fin.snoc t t_last)
          (fun k : Fin (d + 1) ↦ t_last + c k)))
      reAtTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun t_last : ℂ ↦
        ((1 / 4 : ℂ) ^ M * Complex.exp (-t_last)) •
          (Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2)) * t_last)) •
            lastUpSlice (offShellBetheState η ξ (Fin.snoc t t_last)
              (fun k : Fin (d + 1) ↦ t_last + c k))))
        reAtTop (nhds 0) := by
      simpa using ((tendsto_const_nhds (x := (1 / 4 : ℂ) ^ M)).mul tendsto_exp_neg_reAtTop).smul hU
    refine hmul.congr fun t_last ↦ ?_
    rw [smul_smul, mul_assoc, ← Complex.exp_add]
    congr 2; ring
  have hD' : Filter.Tendsto (fun t_last : ℂ ↦
      ((1 / 4 : ℂ) ^ M * Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2) + 1) * t_last))) •
        lastDownSlice (offShellBetheState η ξ (Fin.snoc t t_last)
          (fun k : Fin (d + 1) ↦ t_last + c k)))
      reAtTop
      (nhds (((1 / 4 : ℂ) ^ M * multiDivergenceCoeff η ξ c N 0) •
        ((doubleBInf η ξ t ^ d) *ᵥ omegaPlusVec N))) := by
    have hmul := (tendsto_const_nhds (x := (1 / 4 : ℂ) ^ M)).smul hD
    convert hmul using 1
    · ext t_last; rw [smul_smul]
    · rw [smul_smul]
  have hpref := allFinite_prefix_tendsto η ξ t v
    (fun t_last ↦
      ((1 / 4 : ℂ) ^ M * Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2) + 1) * t_last))) •
        lastUpSlice (offShellBetheState η ξ (Fin.snoc t t_last)
          (fun k : Fin (d + 1) ↦ t_last + c k)))
    (fun t_last ↦
      ((1 / 4 : ℂ) ^ M * Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2) + 1) * t_last))) •
        lastDownSlice (offShellBetheState η ξ (Fin.snoc t t_last)
          (fun k : Fin (d + 1) ↦ t_last + c k)))
    0 (((1 / 4 : ℂ) ^ M * multiDivergenceCoeff η ξ c N 0) •
      ((doubleBInf η ξ t ^ d) *ᵥ omegaPlusVec N))
    hU0 hD'
  have hlim_eq :
      Complex.exp (-2 * (M : ℂ) * η) • tensorLastUp (offShellBetheStatePrefix η ξ t v 0) +
        tensorLastDown (offShellBetheStatePrefix η ξ t v
          (((1 / 4 : ℂ) ^ M * multiDivergenceCoeff η ξ c N 0) •
            ((doubleBInf η ξ t ^ d) *ᵥ omegaPlusVec N))) =
      multiDivergenceCoeff η ξ c N M •
        tensorLastDown (offShellBetheStatePrefix η ξ t v
          ((doubleBInf η ξ t ^ d) *ᵥ omegaPlusVec N)) := by
    rw [offShellBetheStatePrefix_map_zero, tensorLastUp_zero, smul_zero, zero_add,
      offShellBetheStatePrefix_smul, tensorLastDown_smul]
    congr 1
    dsimp only [multiDivergenceCoeff]
    simp only [pow_zero, one_mul]
  rw [← hlim_eq]
  refine hpref.congr fun t_last ↦ ?_
  rw [tensorLastUp_smul, tensorLastDown_smul, ← smul_add,
    ← eq_tensorLastUp_add_tensorLastDown, offShellBetheStatePrefix_smul, smul_smul,
    offShellBetheState_append]
  congr 1
  have h4 : (4 : ℂ) ^ M * (1 / 4 : ℂ) ^ M = 1 := by
    rw [← mul_pow]; norm_num
  have hexp : Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2) + 1 + 2 * (M : ℂ)) * t_last)) =
      Complex.exp (-2 * (M : ℂ) * t_last) *
        Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2) + 1) * t_last)) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc (4 : ℂ) ^ M * Complex.exp (-2 * (M : ℂ) * t_last) *
        ((1 / 4 : ℂ) ^ M * Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2) + 1) * t_last)))
      = ((4 : ℂ) ^ M * (1 / 4 : ℂ) ^ M) *
          (Complex.exp (-2 * (M : ℂ) * t_last) *
            Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2) + 1) * t_last))) := by ring
    _ = Complex.exp (-(((d + 1 : ℂ) * (2 * (N : ℂ) + 2) + 1 + 2 * (M : ℂ)) * t_last)) := by
        rw [h4, one_mul, ← hexp]

/-- Exact scalar amplitude for a single diverging rapidity $v_M = t_{N+1} + c$. -/
@[expose] noncomputable def singleDivergenceCoeff (η ξ c : ℂ) (N M : ℕ) : ℂ :=
  (-1 : ℂ) ^ N * (1 / 4 : ℂ) ^ (N + M + 1) * b η *
    Complex.exp ((2 * (N : ℂ) + 2) * c - ((N : ℂ) + 3 / 2) * η - ξ)

theorem singleDivergenceCoeff_def (η ξ c : ℂ) (N M : ℕ) :
    singleDivergenceCoeff η ξ c N M =
      (-1 : ℂ) ^ N * (1 / 4 : ℂ) ^ (N + M + 1) * b η *
        Complex.exp ((2 * (N : ℂ) + 2) * c - ((N : ℂ) + 3 / 2) * η - ξ) := rfl

theorem singleDivergenceCoeff_ne_zero {η ξ c : ℂ} (hη : b η ≠ 0) (N M : ℕ) :
    singleDivergenceCoeff η ξ c N M ≠ 0 :=
  mul_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero N (by norm_num)) (pow_ne_zero _ (by norm_num))) hη)
    (Complex.exp_ne_zero _)

/-- **Dominant Term — Single Diverging Rapidity (`ReflectingBC12.tex`, Section 4.3.2,
lines 414–422)**:
When $v_M = t_{N+1} + c$ diverges with $t_{N+1}$ while $v_0, \dots, v_{M-1}$ remain fixed as
$\mathrm{Re}(t_{N+1}) \to +\infty$, the rescaled Bethe state
$e^{-(2N + 3 + 2M)t_{N+1}} \lvert v_0 \cdots v_{M-1}, t_{N+1} + c \rangle$ converges to
`singleDivergenceCoeff η ξ c N M • tensorLastDown (offShellBetheState η ξ t v)`. -/
theorem singleDivergence_dominant_term (η ξ c : ℂ) {N M : ℕ} (t : Fin N → ℂ) (v : Fin M → ℂ) :
    Filter.Tendsto (fun t_last : ℂ ↦
        Complex.exp (-((2 * (N : ℂ) + 3 + 2 * (M : ℂ)) * t_last)) •
          offShellBetheState η ξ (Fin.snoc t t_last) (Fin.snoc v (t_last + c)))
      reAtTop
      (nhds (singleDivergenceCoeff η ξ c N M • tensorLastDown (offShellBetheState η ξ t v))) := by
  have h0 := multiDivergence_dominant_term η ξ t v (fun _ : Fin (0 + 1) ↦ c)
  have hcoeff : multiDivergenceCoeff η ξ (fun _ : Fin (0 + 1) ↦ c) N M =
      singleDivergenceCoeff η ξ c N M := by
    dsimp only [multiDivergenceCoeff, singleDivergenceCoeff]
    have hsum0 : (∑ i : Fin 0,
        (∏ j ∈ Finset.univ.filter (fun j : Fin (0 + 1) ↦ i.succ < j),
          -(1 / 2 : ℂ) * b (c + η) * Complex.exp ((2 * (N : ℂ) + 1) * c - η)) *
        (-(1 / 2 : ℂ) * b η * Complex.exp ((2 * (N : ℂ) + 2) * c - η) *
          (-1 : ℂ) ^ (N + 1) * (1 / 2 : ℂ) ^ (2 * N + 1) *
          Complex.exp ((2 * ((0 - i.succ.1 : ℕ) : ℂ) - (N : ℂ) - 1 / 2) * η - ξ)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (0 + 1) ↦ j < i.succ),
          -(1 / 2 : ℂ) * b c * Complex.exp ((2 * (N : ℂ) + 1) * c))) = 0 :=
      Finset.sum_empty
    rw [Fin.sum_univ_succ, hsum0, add_zero]
    have hemp1 : (Finset.univ.filter (fun j : Fin (0 + 1) ↦ (0 : Fin (0 + 1)) < j)) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun j ↦ by fin_cases j; simp
    have hemp2 : (Finset.univ.filter (fun j : Fin (0 + 1) ↦ j < (0 : Fin (0 + 1)))) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun j ↦ by fin_cases j; simp
    rw [hemp1, hemp2, Finset.prod_empty, Finset.prod_empty, one_mul, mul_one]
    simp only [Fin.val_zero, Nat.sub_self, Nat.cast_zero, mul_zero, zero_sub]
    have hpow4 : (1 / 4 : ℂ) ^ (N + M + 1) =
        (1 / 4 : ℂ) ^ M * ((1 / 2 : ℂ) * (1 / 2 : ℂ) ^ (2 * N + 1)) := by
      have h4 : (1 / 4 : ℂ) = (1 / 2 : ℂ) ^ 2 := by norm_num
      rw [h4, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]
      congr 1; omega
    have hsign : -((-1 : ℂ) ^ (N + 1)) = (-1 : ℂ) ^ N := by rw [pow_succ']; ring
    calc (1 / 4 : ℂ) ^ M *
          (-(1 / 2 : ℂ) * b η * Complex.exp ((2 * (N : ℂ) + 2) * c - η) *
            (-1 : ℂ) ^ (N + 1) * (1 / 2 : ℂ) ^ (2 * N + 1) *
            Complex.exp ((-(N : ℂ) - 1 / 2) * η - ξ))
        = (-((-1 : ℂ) ^ (N + 1))) *
            ((1 / 4 : ℂ) ^ M * ((1 / 2 : ℂ) * (1 / 2 : ℂ) ^ (2 * N + 1))) * b η *
            (Complex.exp ((2 * (N : ℂ) + 2) * c - η) *
              Complex.exp ((-(N : ℂ) - 1 / 2) * η - ξ)) := by ring
      _ = (-1 : ℂ) ^ N * (1 / 4 : ℂ) ^ (N + M + 1) * b η *
            Complex.exp ((2 * (N : ℂ) + 2) * c - ((N : ℂ) + 3 / 2) * η - ξ) := by
          rw [hsign, hpow4, ← Complex.exp_add]
          congr 2; ring
  have hvec : offShellBetheStatePrefix η ξ t v ((doubleBInf η ξ t ^ 0) *ᵥ omegaPlusVec N) =
      offShellBetheState η ξ t v := by
    rw [pow_zero, Matrix.one_mulVec, offShellBetheStatePrefix_omegaPlusVec]
  rw [hcoeff, hvec] at h0
  refine h0.congr fun t_last ↦ ?_
  have happ : Fin.append v (fun _ : Fin (0 + 1) ↦ t_last + c) = Fin.snoc v (t_last + c) := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.append, Fin.addCases]
    · intro j
      simp [Fin.append, Fin.addCases]
  rw [happ]
  congr 1
  congr 1; ring

end Papers.arxiv_1709_07416
