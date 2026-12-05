module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Harekrishna Das, and
   Nijamuddin Ali, "Study of LG-Holling type III predator-prey model with disease in predator",
   arXiv:1706.09144 (v1, 2017-06-28), https://arxiv.org/abs/1706.09144. Original paper copyright
   (c) 2017 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1706_09144.Equilibria
public import Papers.arxiv_1706_09144.ExistenceBoundedness

/-!
# Volterra–Goh Lyapunov Functional and Section 5.2 Unweighted Quadratic-Form Disproof

Volterra–Goh Lyapunov barrier functional, exact orbital time-derivative identity, weighted and
unweighted quadratic-form matrices, exact null vector `![0, 1, -1]` showing `B - 2 F + C = 0`,
unconditional impossibility of simultaneous strict positivity of the three leading principal minors
`P₁, P₂, P₃`, and concrete minor witnesses (Shaikh, Das, and Ali, `arXiv:1706.09144v1`, Section
5.2).

## Main declarations

* **Solution bridge & Volterra–Goh functional**:
  `Papers.arxiv_1706_09144.LeslieGowerParams.eqOn_globalSol_of_univ_of_mem_nonnegOrthant`,
  `Papers.arxiv_1706_09144.volterraTerm`, `Papers.arxiv_1706_09144.volterraTerm_def`,
  `Papers.arxiv_1706_09144.volterraTerm_self`, `Papers.arxiv_1706_09144.volterraTerm_nonneg`,
  `Papers.arxiv_1706_09144.volterraTerm_pos_of_ne`,
  `Papers.arxiv_1706_09144.volterraTerm_eq_zero_iff`,
  `Papers.arxiv_1706_09144.volterraTerm_antitoneOn`,
  `Papers.arxiv_1706_09144.volterraTerm_monotoneOn`,
  `Papers.arxiv_1706_09144.volterraLyapunov`, `Papers.arxiv_1706_09144.volterraLyapunov_def`,
  `Papers.arxiv_1706_09144.volterraLyapunov_self`,
  `Papers.arxiv_1706_09144.volterraLyapunov_nonneg`,
  `Papers.arxiv_1706_09144.volterraLyapunov_eq_zero_iff`.
* **Quadratic-form matrices & orbital derivative**:
  `Papers.arxiv_1706_09144.LeslieGowerParams.weightedLyapunovMatrix`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.weightedLyapunovMatrix_def`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.paperQuadraticMatrix`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.paperQuadraticMatrix_def`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.paperMinorP₁`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.paperMinorP₂`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.paperMinorP₃`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.hasDerivWithinAt_volterraLyapunov_along`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.hasDerivAt_volterraLyapunov_eq`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.hasDerivAt_paperLyapunov_eq`.
* **Section 5.2 impossibility & witnesses**:
  `Papers.arxiv_1706_09144.LeslieGowerParams.paperQuadraticMatrix_nullVec`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.sylvester_fin_three_identity`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.not_paperGlobalStabilityMinors`,
  `Papers.arxiv_1706_09144.paramGlobalLaSalle_paperMinors_witness`,
  `Papers.arxiv_1706_09144.paramGlobalWeighted_paperMinors_witness`.

## Source correspondence

Anchored to `AASK_HKD_NA.tex`:
- Section 5.2 (Global Stability, L357–410): `volterraTerm`, `volterraLyapunov`,
  `weightedLyapunovMatrix`, `paperQuadraticMatrix`, `paperMinorP₁`–`paperMinorP₃`,
  `hasDerivAt_volterraLyapunov_eq`, `hasDerivAt_paperLyapunov_eq`, `paperQuadraticMatrix_nullVec`,
  `not_paperGlobalStabilityMinors`.

## Formalization notes

- Section 5.2 (L358–410): line 388 prints `-θ z_*` in place of `-θ y_*`, and the unweighted
  quadratic-form matrix `Q = paperQuadraticMatrix` satisfies
  `![0, 1, -1] ⬝ᵥ (Q *ᵥ ![0, 1, -1]) = B - 2 F + C = 0` identically
  (`paperQuadraticMatrix_nullVec`), so `Q` is never positive definite and
  `paperMinorP₁ > 0 ∧ paperMinorP₂ > 0 ∧ paperMinorP₃ > 0` fails unconditionally for all
  parameters and states (`not_paperGlobalStabilityMinors`, witnessed on `paramGlobalLaSalle` and
  `paramGlobalWeighted`).
-/

@[expose] public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_1706_09144

private lemma vec_three_zero (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private lemma vec_three_one (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private lemma vec_three_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

/-! ### 1. Global Solution Bridge from `Set.univ` to `nonnegOrthant` -/

namespace LeslieGowerParams

/-- Any global forward ODE solution on `Set.univ` starting in `nonnegOrthant` automatically stays
in `P.domainStrip` and `nonnegOrthant` (and in `posOrthant` if `s₀ ∈ posOrthant`), and agrees with
`P.globalSol` on `[0, ∞)`. -/
theorem eqOn_globalSol_of_univ_of_mem_nonnegOrthant (P : LeslieGowerParams) (hP : P.IsPositive)
    {s₀ : Fin 3 → ℝ} (hs₀ : s₀ ∈ nonnegOrthant) {y : ℝ → Fin 3 → ℝ}
    (hy : ODE.IsGlobalForwardODESol P.vectorField univ s₀ y) :
    (∀ t ≥ 0, y t ∈ P.domainStrip) ∧ (∀ t ≥ 0, y t ∈ nonnegOrthant) ∧
      (s₀ ∈ posOrthant → ∀ t ≥ 0, y t ∈ posOrthant) ∧
      EqOn y (P.globalSol hP s₀ hs₀) (Ici 0) := by
  have hdom : ∀ t ≥ 0, y t ∈ P.domainStrip := by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := {t ∈ Ici 0 | y t ∈ P.domainStripᶜ}
    have hS_closed : IsClosed S := hy.continuousOn.preimage_isClosed_of_isClosed isClosed_Ici
      P.isOpen_domainStrip.isClosed_compl
    have htstar_mem : sInf S ∈ S := hS_closed.csInf_mem hnot ⟨0, fun _ ht ↦ ht.1⟩
    have htstar_pos : 0 < sInf S := lt_of_le_of_ne htstar_mem.1 fun h0 ↦ by
      have h0mem : y 0 ∈ P.domainStrip := by
        rw [hy.apply_zero]; exact P.nonnegOrthant_subset_domainStrip hP.k₂_pos hs₀
      exact htstar_mem.2 (h0 ▸ h0mem)
    have hnonneg_lt : ∀ t ∈ Ico 0 (sInf S), y t ∈ nonnegOrthant := fun t ht ↦ by
      have hloc : ODE.IsLocalForwardODESol P.vectorField P.domainStrip s₀ t y := by
        refine ⟨ht.1, hy.apply_zero, fun s hs ↦ ?_, fun s hs ↦
          (hy.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self⟩
        by_contra hns
        exact not_le_of_gt (hs.2.trans_lt ht.2) (csInf_le ⟨0, fun _ hr ↦ hr.1⟩ ⟨hs.1, hns⟩)
      exact P.nonnegOrthant_invariant_of_isLocalForwardODESol hP.k₁_pos hloc hs₀ t ⟨ht.1, le_rfl⟩
    have htend : Tendsto (fun t ↦ y t 0) (𝓝[Ico 0 (sInf S)] sInf S) (𝓝 (y (sInf S) 0)) :=
      (continuous_apply 0).continuousAt.tendsto.comp
        ((hy.continuousOn (sInf S) htstar_mem.1).mono Ico_subset_Ici_self)
    have hne : (𝓝[Ico 0 (sInf S)] sInf S).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
    have hge0 : 0 ≤ y (sInf S) 0 :=
      ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht ↦ hnonneg_lt t ht 0)
    exact htstar_mem.2 (by rw [mem_domainStrip_iff]; linarith [hP.k₂_pos])
  have heq : EqOn y (P.globalSol hP s₀ hs₀) (Ici 0) :=
    P.eqOn_globalSol_of_univ hP hs₀ hy hdom
  exact ⟨hdom, fun t ht ↦ by rw [heq ht]; exact P.globalSol_mem_nonnegOrthant hP hs₀ ht,
    fun hs₀_pos t ht ↦ by
      have hpos := P.globalSol_mem_posOrthant hP hs₀_pos ht
      simpa only [heq ht] using hpos,
    heq⟩

end LeslieGowerParams

/-! ### 2. Volterra–Goh Lyapunov Functional and Quadratic-Form Identities -/

/-- One-dimensional Volterra–Goh barrier term `u - e - e * log (u / e)`. -/
noncomputable def volterraTerm (e u : ℝ) : ℝ := u - e - e * Real.log (u / e)

/-- Definitional equality for `Papers.arxiv_1706_09144.volterraTerm`. -/
theorem volterraTerm_def (e u : ℝ) : volterraTerm e u = u - e - e * Real.log (u / e) := rfl

@[simp, grind =] theorem volterraTerm_self {e : ℝ} (he : e ≠ 0) : volterraTerm e e = 0 := by
  simp [volterraTerm_def, div_self he]

/-- `volterraTerm e u` is nonnegative for all `e > 0` and `u > 0`. -/
theorem volterraTerm_nonneg {e u : ℝ} (he : 0 < e) (hu : 0 < u) : 0 ≤ volterraTerm e u := by
  have hlog : Real.log (u / e) ≤ u / e - 1 := Real.log_le_sub_one_of_pos (div_pos hu he)
  have hmul := mul_le_mul_of_nonneg_left hlog he.le
  rw [mul_sub, mul_div_cancel₀ _ he.ne', mul_one] at hmul
  rw [volterraTerm_def]; linarith

/-- `volterraTerm e u` is strictly positive for `e > 0`, `u > 0`, and `u ≠ e`. -/
theorem volterraTerm_pos_of_ne {e u : ℝ} (he : 0 < e) (hu : 0 < u) (hne : u ≠ e) :
    0 < volterraTerm e u := by
  have hlt := Real.log_lt_sub_one_of_pos (div_pos hu he) (by
    rw [ne_eq, div_eq_one_iff_eq he.ne']; exact hne)
  have hmul := mul_lt_mul_of_pos_left hlt he
  rw [mul_sub, mul_div_cancel₀ _ he.ne', mul_one] at hmul
  rw [volterraTerm_def]; linarith

/-- Zero characterization for `volterraTerm e u` when `0 < e` and `0 < u`. -/
theorem volterraTerm_eq_zero_iff {e u : ℝ} (he : 0 < e) (hu : 0 < u) :
    volterraTerm e u = 0 ↔ u = e := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact volterraTerm_self he.ne'⟩
  by_contra hne
  exact (volterraTerm_pos_of_ne he hu hne).ne' h0

/-- `volterraTerm e` is antitone on `(0, e]`. -/
theorem volterraTerm_antitoneOn {e : ℝ} (he : 0 < e) : AntitoneOn (volterraTerm e) (Ioc 0 e) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun u ↦ 1 - e / u) (convex_Ioc 0 e) ?_ ?_ ?_
  · intro u hu
    have hdivc : ContinuousAt (fun x : ℝ ↦ x / e) u :=
      continuousAt_id.div continuousAt_const he.ne'
    have hcont : ContinuousAt (volterraTerm e) u :=
      (continuousAt_id.sub continuousAt_const).sub
        (continuousAt_const.mul (hdivc.log (div_pos hu.1 he).ne'))
    exact hcont.continuousWithinAt
  · intro u hu
    rw [interior_Ioc] at hu
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / e) (1 / e) u := (hasDerivAt_id' u).div_const e
    have hlog : HasDerivAt (fun x ↦ Real.log (x / e)) ((u / e)⁻¹ * (1 / e)) u := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_log (div_pos hu.1 he).ne').comp u hdiv
    exact (((hasDerivAt_id' u).sub_const e).sub (hlog.const_mul e)).congr_deriv
      (by field_simp [he.ne', hu.1.ne']) |>.hasDerivWithinAt
  · intro u hu
    rw [interior_Ioc] at hu
    have hle : 1 ≤ e / u := (one_le_div hu.1).mpr hu.2.le
    linarith

/-- `volterraTerm e` is monotone on `[e, ∞)`. -/
theorem volterraTerm_monotoneOn {e : ℝ} (he : 0 < e) : MonotoneOn (volterraTerm e) (Ici e) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u ↦ 1 - e / u) (convex_Ici e) ?_ ?_ ?_
  · intro u hu
    have hu_pos : 0 < u := he.trans_le hu
    have hdivc : ContinuousAt (fun x : ℝ ↦ x / e) u :=
      continuousAt_id.div continuousAt_const he.ne'
    have hcont : ContinuousAt (volterraTerm e) u :=
      (continuousAt_id.sub continuousAt_const).sub
        (continuousAt_const.mul (hdivc.log (div_pos hu_pos he).ne'))
    exact hcont.continuousWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    have hu_pos : 0 < u := he.trans hu
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / e) (1 / e) u := (hasDerivAt_id' u).div_const e
    have hlog : HasDerivAt (fun x ↦ Real.log (x / e)) ((u / e)⁻¹ * (1 / e)) u := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_log (div_pos hu_pos he).ne').comp u hdiv
    exact (((hasDerivAt_id' u).sub_const e).sub (hlog.const_mul e)).congr_deriv
      (by field_simp [he.ne', hu_pos.ne']) |>.hasDerivWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    have hle : e / u ≤ 1 := (div_le_one (he.trans hu)).mpr hu.le
    linarith

/-- Weighted Volterra–Goh Lyapunov functional `∑ i, w i * (s i - e i - e i * log (s i / e i))`. -/
noncomputable def volterraLyapunov (w e s : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, w i * volterraTerm (e i) (s i)

/-- Definitional equality for `Papers.arxiv_1706_09144.volterraLyapunov`. -/
theorem volterraLyapunov_def (w e s : Fin 3 → ℝ) :
    volterraLyapunov w e s = ∑ i : Fin 3, w i * volterraTerm (e i) (s i) := rfl

@[simp, grind =] theorem volterraLyapunov_self (w : Fin 3 → ℝ) {e : Fin 3 → ℝ}
    (he : e ∈ posOrthant) : volterraLyapunov w e e = 0 := by
  simp [volterraLyapunov_def, fun i ↦ volterraTerm_self (he i).ne']

/-- Nonnegativity of `volterraLyapunov w e s` when `w ≥ 0` and `e, s ∈ posOrthant`. -/
theorem volterraLyapunov_nonneg {w e s : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (he : e ∈ posOrthant) (hs : s ∈ posOrthant) : 0 ≤ volterraLyapunov w e s :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (volterraTerm_nonneg (he i) (hs i))

/-- Zero characterization for `volterraLyapunov w e s` when `w > 0` and `e, s ∈ posOrthant`. -/
theorem volterraLyapunov_eq_zero_iff {w e s : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (he : e ∈ posOrthant) (hs : s ∈ posOrthant) : volterraLyapunov w e s = 0 ↔ s = e := by
  rw [volterraLyapunov_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (hw i).le (volterraTerm_nonneg (he i) (hs i))]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h i _ ↦ by rw [h, volterraTerm_self (he i).ne', mul_zero]⟩
  have hi := (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left (hw i).ne'
  exact (volterraTerm_eq_zero_iff (he i) (hs i)).mp hi

namespace LeslieGowerParams

/-- Symmetric quadratic matrix `Q_w(x)` representing `-d/dt (volterraLyapunov w E_* (s t))` for
positive weight vector `w : Fin 3 → ℝ`. At `w = ![1, 1, 1]`, this specializes identically to
the matrix `Q` of Section 5.2. -/
noncomputable def weightedLyapunovMatrix (P : LeslieGowerParams) (w : Fin 3 → ℝ)
    (x_ y_ z_ x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let A := w 0 * (P.b₁ - P.c₁ * (y_ + P.p * z_) * (x * x_ - P.k₁) /
      ((x_ ^ 2 + P.k₁) * (x ^ 2 + P.k₁)))
  let B := w 1 * P.c₂ / (x + P.k₂)
  let C := w 2 * P.c₃ / (x + P.k₂)
  let F := ((w 1 * P.c₂ + w 2 * P.c₃) / (x + P.k₂) + (w 1 - w 2) * P.theta) / 2
  let H := (w 0 * P.c₁ * x / (x ^ 2 + P.k₁) -
      w 1 * P.c₂ * (y_ + z_) / ((x_ + P.k₂) * (x + P.k₂))) / 2
  let G := (w 0 * P.p * P.c₁ * x / (x ^ 2 + P.k₁) -
      w 2 * P.c₃ * (y_ + z_) / ((x_ + P.k₂) * (x + P.k₂))) / 2
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => A | 0, 1 => H | 0, 2 => G
    | 1, 0 => H | 1, 1 => B | 1, 2 => F
    | 2, 0 => G | 2, 1 => F | 2, 2 => C

/-- Definitional equality for `LeslieGowerParams.weightedLyapunovMatrix`. -/
theorem weightedLyapunovMatrix_def (P : LeslieGowerParams) (w : Fin 3 → ℝ) (x_ y_ z_ x : ℝ) :
    P.weightedLyapunovMatrix w x_ y_ z_ x = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => w 0 * (P.b₁ - P.c₁ * (y_ + P.p * z_) * (x * x_ - P.k₁) /
          ((x_ ^ 2 + P.k₁) * (x ^ 2 + P.k₁)))
      | 0, 1 => (w 0 * P.c₁ * x / (x ^ 2 + P.k₁) -
          w 1 * P.c₂ * (y_ + z_) / ((x_ + P.k₂) * (x + P.k₂))) / 2
      | 0, 2 => (w 0 * P.p * P.c₁ * x / (x ^ 2 + P.k₁) -
          w 2 * P.c₃ * (y_ + z_) / ((x_ + P.k₂) * (x + P.k₂))) / 2
      | 1, 0 => (w 0 * P.c₁ * x / (x ^ 2 + P.k₁) -
          w 1 * P.c₂ * (y_ + z_) / ((x_ + P.k₂) * (x + P.k₂))) / 2
      | 1, 1 => w 1 * P.c₂ / (x + P.k₂)
      | 1, 2 => ((w 1 * P.c₂ + w 2 * P.c₃) / (x + P.k₂) + (w 1 - w 2) * P.theta) / 2
      | 2, 0 => (w 0 * P.p * P.c₁ * x / (x ^ 2 + P.k₁) -
          w 2 * P.c₃ * (y_ + z_) / ((x_ + P.k₂) * (x + P.k₂))) / 2
      | 2, 1 => ((w 1 * P.c₂ + w 2 * P.c₃) / (x + P.k₂) + (w 1 - w 2) * P.theta) / 2
      | 2, 2 => w 2 * P.c₃ / (x + P.k₂) := rfl

/-- Exact Section 5.2 symmetric quadratic-form matrix `Q` (unweighted `w = ![1, 1, 1]`). -/
noncomputable def paperQuadraticMatrix (P : LeslieGowerParams) (x_ y_ z_ x : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  P.weightedLyapunovMatrix ![1, 1, 1] x_ y_ z_ x

/-- Definitional equality for `LeslieGowerParams.paperQuadraticMatrix`. -/
theorem paperQuadraticMatrix_def (P : LeslieGowerParams) (x_ y_ z_ x : ℝ) :
    P.paperQuadraticMatrix x_ y_ z_ x = P.weightedLyapunovMatrix ![1, 1, 1] x_ y_ z_ x := rfl

@[simp, grind =] theorem paperQuadraticMatrix_apply_zero_zero (P : LeslieGowerParams)
    (x_ y_ z_ x : ℝ) :
    P.paperQuadraticMatrix x_ y_ z_ x 0 0 =
      P.b₁ - P.c₁ * (y_ + P.p * z_) * (x * x_ - P.k₁) / ((x_ ^ 2 + P.k₁) * (x ^ 2 + P.k₁)) := by
  simp [paperQuadraticMatrix_def, weightedLyapunovMatrix_def]
@[simp, grind =] theorem paperQuadraticMatrix_apply_one_one (P : LeslieGowerParams)
    (x_ y_ z_ x : ℝ) :
    P.paperQuadraticMatrix x_ y_ z_ x 1 1 = P.c₂ / (x + P.k₂) := by
  simp [paperQuadraticMatrix_def, weightedLyapunovMatrix_def]
@[simp, grind =] theorem paperQuadraticMatrix_apply_two_two (P : LeslieGowerParams)
    (x_ y_ z_ x : ℝ) :
    P.paperQuadraticMatrix x_ y_ z_ x 2 2 = P.c₃ / (x + P.k₂) := by
  simp [paperQuadraticMatrix_def, weightedLyapunovMatrix_def, vec_three_two]
@[simp, grind =] theorem paperQuadraticMatrix_apply_one_two (P : LeslieGowerParams)
    (x_ y_ z_ x : ℝ) :
    P.paperQuadraticMatrix x_ y_ z_ x 1 2 = (P.c₂ + P.c₃) / (2 * (x + P.k₂)) := by
  simp [paperQuadraticMatrix_def, weightedLyapunovMatrix_def, vec_three_two]
  field_simp
@[simp, grind =] theorem paperQuadraticMatrix_apply_zero_one (P : LeslieGowerParams)
    (x_ y_ z_ x : ℝ) :
    P.paperQuadraticMatrix x_ y_ z_ x 0 1 =
      (P.c₁ * x / (x ^ 2 + P.k₁) - P.c₂ * (y_ + z_) / ((x_ + P.k₂) * (x + P.k₂))) / 2 := by
  simp [paperQuadraticMatrix_def, weightedLyapunovMatrix_def]
@[simp, grind =] theorem paperQuadraticMatrix_apply_zero_two (P : LeslieGowerParams)
    (x_ y_ z_ x : ℝ) :
    P.paperQuadraticMatrix x_ y_ z_ x 0 2 =
      (P.p * P.c₁ * x / (x ^ 2 + P.k₁) - P.c₃ * (y_ + z_) / ((x_ + P.k₂) * (x + P.k₂))) / 2 := by
  simp [paperQuadraticMatrix_def, weightedLyapunovMatrix_def, vec_three_two]

/-- First leading principal minor `P₁ = A` of `P.paperQuadraticMatrix x_ y_ z_ x`. -/
noncomputable def paperMinorP₁ (P : LeslieGowerParams) (x_ y_ z_ x : ℝ) : ℝ :=
  P.paperQuadraticMatrix x_ y_ z_ x 0 0

/-- Second leading principal minor `P₂ = A B - H ^ 2` of `P.paperQuadraticMatrix x_ y_ z_ x`. -/
noncomputable def paperMinorP₂ (P : LeslieGowerParams) (x_ y_ z_ x : ℝ) : ℝ :=
  let Q := P.paperQuadraticMatrix x_ y_ z_ x
  Q 0 0 * Q 1 1 - Q 0 1 ^ 2

/-- Third leading principal minor `P₃ = det Q` of `P.paperQuadraticMatrix x_ y_ z_ x`. -/
noncomputable def paperMinorP₃ (P : LeslieGowerParams) (x_ y_ z_ x : ℝ) : ℝ :=
  (P.paperQuadraticMatrix x_ y_ z_ x).det

/-- Definitional equality for `LeslieGowerParams.paperMinorP₁`. -/
theorem paperMinorP₁_def (P : LeslieGowerParams) (x_ y_ z_ x : ℝ) :
    P.paperMinorP₁ x_ y_ z_ x = P.paperQuadraticMatrix x_ y_ z_ x 0 0 := rfl

/-- Definitional equality for `LeslieGowerParams.paperMinorP₂`. -/
theorem paperMinorP₂_def (P : LeslieGowerParams) (x_ y_ z_ x : ℝ) :
    P.paperMinorP₂ x_ y_ z_ x =
      P.paperQuadraticMatrix x_ y_ z_ x 0 0 * P.paperQuadraticMatrix x_ y_ z_ x 1 1 -
        P.paperQuadraticMatrix x_ y_ z_ x 0 1 ^ 2 := rfl

/-- Definitional equality for `LeslieGowerParams.paperMinorP₃`. -/
theorem paperMinorP₃_def (P : LeslieGowerParams) (x_ y_ z_ x : ℝ) :
    P.paperMinorP₃ x_ y_ z_ x = (P.paperQuadraticMatrix x_ y_ z_ x).det := rfl

/-- Orbital `HasDerivWithinAt` identity for `volterraLyapunov w ![x_, y_, z_]` along any
trajectory `s` of `P.vectorField` passing through `posOrthant`. -/
theorem hasDerivWithinAt_volterraLyapunov_along (P : LeslieGowerParams) (hP : P.IsPositive)
    (w : Fin 3 → ℝ) {x_ y_ z_ : ℝ} (hx_ : 0 < x_) (hy_ : 0 < y_) (hz_ : 0 < z_)
    (hvf : P.vectorField ![x_, y_, z_] = 0)
    {s : ℝ → Fin 3 → ℝ} {S : Set ℝ} {t : ℝ} (ht_pos : s t ∈ posOrthant)
    (hs_deriv : HasDerivWithinAt s (P.vectorField (s t)) S t) :
    HasDerivWithinAt (fun τ ↦ volterraLyapunov w ![x_, y_, z_] (s τ))
      (-((s t - ![x_, y_, z_]) ⬝ᵥ
        (P.weightedLyapunovMatrix w x_ y_ z_ (s t 0) *ᵥ (s t - ![x_, y_, z_])))) S t := by
  have hk₁ : P.k₁ + x_ ^ 2 ≠ 0 := (P.k₁_add_sq_pos hP.k₁_pos x_).ne'
  have hk₁x : P.k₁ + s t 0 ^ 2 ≠ 0 := (P.k₁_add_sq_pos hP.k₁_pos (s t 0)).ne'
  have hk₁' : x_ ^ 2 + P.k₁ ≠ 0 := by linarith [hP.k₁_pos, sq_nonneg x_]
  have hk₁x' : s t 0 ^ 2 + P.k₁ ≠ 0 := by linarith [hP.k₁_pos, sq_nonneg (s t 0)]
  have hk₂ : P.k₂ + x_ ≠ 0 := by linarith [hP.k₂_pos]
  have hk₂x : P.k₂ + s t 0 ≠ 0 := by linarith [hP.k₂_pos, ht_pos 0]
  have hk₂' : x_ + P.k₂ ≠ 0 := by linarith [hP.k₂_pos]
  have hk₂x' : s t 0 + P.k₂ ≠ 0 := by linarith [hP.k₂_pos, ht_pos 0]
  have hE0 : (![x_, y_, z_] : Fin 3 → ℝ) 0 = x_ := rfl
  have hE1 : (![x_, y_, z_] : Fin 3 → ℝ) 1 = y_ := rfl
  have hE2 : (![x_, y_, z_] : Fin 3 → ℝ) 2 = z_ := rfl
  have heq0 : P.a₁ = P.b₁ * x_ + P.c₁ * x_ * y_ / (P.k₁ + x_ ^ 2) +
      P.p * P.c₁ * x_ * z_ / (P.k₁ + x_ ^ 2) := by
    have h0 : (![x_, y_, z_] : Fin 3 → ℝ) 0 * P.perCapitaPrey ![x_, y_, z_] = 0 := by
      rw [P.mul_perCapitaPrey_eq ![x_, y_, z_], hvf]; rfl
    rw [hE0] at h0
    have hpc := (mul_eq_zero.mp h0).resolve_left hx_.ne'
    rw [perCapitaPrey_def, hE0, hE1, hE2] at hpc
    linarith
  have heq1 : P.a₂ = P.c₂ * (y_ + z_) / (P.k₂ + x_) + P.theta * z_ := by
    have h1 : (![x_, y_, z_] : Fin 3 → ℝ) 1 * P.perCapitaSusceptible ![x_, y_, z_] = 0 := by
      rw [P.mul_perCapitaSusceptible_eq ![x_, y_, z_], hvf]; rfl
    rw [hE1] at h1
    have hpc := (mul_eq_zero.mp h1).resolve_left hy_.ne'
    rw [perCapitaSusceptible_def, hE0, hE1, hE2] at hpc
    linarith
  have heq2 : P.a₃ = P.c₃ * (y_ + z_) / (P.k₂ + x_) - P.theta * y_ := by
    have h2 : (![x_, y_, z_] : Fin 3 → ℝ) 2 * P.perCapitaInfected ![x_, y_, z_] = 0 := by
      rw [P.mul_perCapitaInfected_eq ![x_, y_, z_], hvf]; rfl
    rw [hE2] at h2
    have hpc := (mul_eq_zero.mp h2).resolve_left hz_.ne'
    rw [perCapitaInfected_def, hE0, hE1, hE2] at hpc
    linarith
  have hE_pos : ![x_, y_, z_] ∈ posOrthant := fun i ↦ by fin_cases i <;> simpa
  have hcoord (i : Fin 3) :
      HasDerivWithinAt (fun τ ↦ w i * volterraTerm (![x_, y_, z_] i) (s τ i))
        (w i * ((s t i - ![x_, y_, z_] i) * (P.vectorField (s t) i / s t i))) S t := by
    have hsi : HasDerivWithinAt (fun τ ↦ s τ i) (P.vectorField (s t) i) S t :=
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 ↦ ℝ) i (s t)).comp_hasDerivWithinAt t
        hs_deriv
    have hs_pos_i : 0 < s t i := ht_pos i
    have he_pos_i : 0 < ![x_, y_, z_] i := hE_pos i
    have hdiv : HasDerivWithinAt (fun τ ↦ s τ i / ![x_, y_, z_] i)
        (P.vectorField (s t) i / ![x_, y_, z_] i) S t := hsi.div_const _
    have hlog : HasDerivWithinAt (fun τ ↦ Real.log (s τ i / ![x_, y_, z_] i))
        ((s t i / ![x_, y_, z_] i)⁻¹ * (P.vectorField (s t) i / ![x_, y_, z_] i)) S t := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_log (div_pos hs_pos_i he_pos_i).ne').comp_hasDerivWithinAt t hdiv
    have hterm : HasDerivWithinAt (fun τ ↦ volterraTerm (![x_, y_, z_] i) (s τ i))
        ((s t i - ![x_, y_, z_] i) * (P.vectorField (s t) i / s t i)) S t := by
      refine ((hsi.sub_const _).sub (hlog.const_mul _)).congr_deriv ?_
      field_simp [hs_pos_i.ne', he_pos_i.ne']
    simpa only [mul_assoc] using hterm.const_mul (w i)
  have hsum : HasDerivWithinAt (fun τ ↦ volterraLyapunov w ![x_, y_, z_] (s τ))
      (∑ i : Fin 3, w i * ((s t i - ![x_, y_, z_] i) * (P.vectorField (s t) i / s t i))) S t := by
    simpa only [volterraLyapunov_def] using HasDerivWithinAt.fun_sum fun i _ ↦ hcoord i
  refine hsum.congr_deriv ?_
  have hr0 : P.vectorField (s t) 0 / s t 0 = P.perCapitaPrey (s t) := by
    rw [← P.mul_perCapitaPrey_eq (s t), mul_div_cancel_left₀ _ (ht_pos 0).ne']
  have hr1 : P.vectorField (s t) 1 / s t 1 = P.perCapitaSusceptible (s t) := by
    rw [← P.mul_perCapitaSusceptible_eq (s t), mul_div_cancel_left₀ _ (ht_pos 1).ne']
  have hr2 : P.vectorField (s t) 2 / s t 2 = P.perCapitaInfected (s t) := by
    rw [← P.mul_perCapitaInfected_eq (s t), mul_div_cancel_left₀ _ (ht_pos 2).ne']
  set dx := s t 0 - x_; set dy := s t 1 - y_; set dz := s t 2 - z_
  have hc0 : P.perCapitaPrey (s t) =
      -(P.b₁ - P.c₁ * (y_ + P.p * z_) * (s t 0 * x_ - P.k₁) /
          ((x_ ^ 2 + P.k₁) * (s t 0 ^ 2 + P.k₁))) * dx -
        (P.c₁ * s t 0 / (s t 0 ^ 2 + P.k₁)) * dy -
        (P.p * P.c₁ * s t 0 / (s t 0 ^ 2 + P.k₁)) * dz := by
    rw [perCapitaPrey_def, heq0]; dsimp [dx, dy, dz]; field_simp [hk₁, hk₁x, hk₁', hk₁x']; ring
  have hc1 : P.perCapitaSusceptible (s t) =
      (P.c₂ * (y_ + z_) / ((x_ + P.k₂) * (s t 0 + P.k₂))) * dx -
        (P.c₂ / (s t 0 + P.k₂)) * dy - (P.c₂ / (s t 0 + P.k₂) + P.theta) * dz := by
    rw [perCapitaSusceptible_def, heq1]; dsimp [dx, dy, dz]; field_simp [hk₂, hk₂x, hk₂', hk₂x']
    ring
  have hc2 : P.perCapitaInfected (s t) =
      (P.c₃ * (y_ + z_) / ((x_ + P.k₂) * (s t 0 + P.k₂))) * dx +
        (P.theta - P.c₃ / (s t 0 + P.k₂)) * dy - (P.c₃ / (s t 0 + P.k₂)) * dz := by
    rw [perCapitaInfected_def, heq2]; dsimp [dx, dy, dz]; field_simp [hk₂, hk₂x, hk₂', hk₂x']
    ring
  simp only [Fin.sum_univ_three, hr0, hr1, hr2, dotProduct, Matrix.mulVec, Pi.sub_apply, hE0, hE1,
    hE2, weightedLyapunovMatrix_def, Matrix.of_apply]
  change w 0 * (dx * P.perCapitaPrey (s t)) + w 1 * (dy * P.perCapitaSusceptible (s t)) +
      w 2 * (dz * P.perCapitaInfected (s t)) = _
  rw [hc0, hc1, hc2]
  dsimp [dx, dy, dz]
  ring

/-- **Exact weighted Volterra–Goh Lyapunov derivative identity**: along `P.globalSol` starting at
`s₀ ∈ posOrthant`, the time derivative of `volterraLyapunov w ![x_, y_, z_]` at any `t > 0` equals
`-(s t - E_*) ⬝ᵥ (P.weightedLyapunovMatrix w x_ y_ z_ (s t 0) *ᵥ (s t - E_*))`. -/
theorem hasDerivAt_volterraLyapunov_eq (P : LeslieGowerParams) (hP : P.IsPositive)
    (w : Fin 3 → ℝ) {x_ y_ z_ : ℝ} (hx_ : 0 < x_) (hy_ : 0 < y_) (hz_ : 0 < z_)
    (hvf : P.vectorField ![x_, y_, z_] = 0) {s₀ : Fin 3 → ℝ} (hs₀ : s₀ ∈ posOrthant)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun τ ↦ volterraLyapunov w ![x_, y_, z_]
        (P.globalSol hP s₀ (posOrthant_subset_nonnegOrthant hs₀) τ))
      (-((P.globalSol hP s₀ (posOrthant_subset_nonnegOrthant hs₀) t - ![x_, y_, z_]) ⬝ᵥ
        (P.weightedLyapunovMatrix w x_ y_ z_
          (P.globalSol hP s₀ (posOrthant_subset_nonnegOrthant hs₀) t 0) *ᵥ
            (P.globalSol hP s₀ (posOrthant_subset_nonnegOrthant hs₀) t - ![x_, y_, z_])))) t :=
  (P.hasDerivWithinAt_volterraLyapunov_along hP w hx_ hy_ hz_ hvf
    (P.globalSol_mem_posOrthant hP hs₀ ht.le)
    (P.globalSol_hasDerivAt_pos hP (posOrthant_subset_nonnegOrthant hs₀) ht).hasDerivWithinAt
    ).hasDerivAt Filter.univ_mem

/-- **Exact unweighted Section 5.2 Lyapunov derivative identity (`dL / dt = -Vᵀ Q V`)**. -/
theorem hasDerivAt_paperLyapunov_eq (P : LeslieGowerParams) (hP : P.IsPositive)
    {x_ y_ z_ : ℝ} (hx_ : 0 < x_) (hy_ : 0 < y_) (hz_ : 0 < z_)
    (hvf : P.vectorField ![x_, y_, z_] = 0) {s₀ : Fin 3 → ℝ} (hs₀ : s₀ ∈ posOrthant)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun τ ↦ volterraLyapunov ![1, 1, 1] ![x_, y_, z_]
        (P.globalSol hP s₀ (posOrthant_subset_nonnegOrthant hs₀) τ))
      (-((P.globalSol hP s₀ (posOrthant_subset_nonnegOrthant hs₀) t - ![x_, y_, z_]) ⬝ᵥ
        (P.paperQuadraticMatrix x_ y_ z_
          (P.globalSol hP s₀ (posOrthant_subset_nonnegOrthant hs₀) t 0) *ᵥ
            (P.globalSol hP s₀ (posOrthant_subset_nonnegOrthant hs₀) t - ![x_, y_, z_])))) t :=
  P.hasDerivAt_volterraLyapunov_eq hP ![1, 1, 1] hx_ hy_ hz_ hvf hs₀ ht

/-! ### 3. Section 5.2 Impossibility (`B - 2 F + C = 0`) and Witnesses -/

/-- **Null vector of `Q`**: the vector `![0, 1, -1]` is identically a null vector of the quadratic
form `P.paperQuadraticMatrix x_ y_ z_ x` (`B - 2 F + C = 0`) for all parameters and states. -/
theorem paperQuadraticMatrix_nullVec (P : LeslieGowerParams) (x_ y_ z_ x : ℝ) :
    (![0, 1, -1] : Fin 3 → ℝ) ⬝ᵥ (P.paperQuadraticMatrix x_ y_ z_ x *ᵥ ![0, 1, -1]) = 0 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, vec_three_zero, vec_three_one,
    vec_three_two, paperQuadraticMatrix_def, weightedLyapunovMatrix_def, Matrix.of_apply]
  ring

/-- Sylvester `3 × 3` symmetric quadratic-form identity. -/
theorem sylvester_fin_three_identity {A B C F G H v₀ v₁ v₂ : ℝ} :
    A * (A * B - H ^ 2) *
        (A * v₀ ^ 2 + B * v₁ ^ 2 + C * v₂ ^ 2 + 2 * H * v₀ * v₁ + 2 * G * v₀ * v₂ +
          2 * F * v₁ * v₂) =
      (A * B - H ^ 2) * (A * v₀ + H * v₁ + G * v₂) ^ 2 +
        ((A * B - H ^ 2) * v₁ + (A * F - G * H) * v₂) ^ 2 +
        A * (A * B * C + 2 * F * G * H - A * F ^ 2 - B * G ^ 2 - C * H ^ 2) * v₂ ^ 2 := by
  ring

/-- **Unconditional impossibility of the Section 5.2 hypothesis**: the principal-minor condition
`paperMinorP₁ > 0 ∧ paperMinorP₂ > 0 ∧ paperMinorP₃ > 0` of Section 5.2 is unsatisfiable for every
parameter record `P` and every `x_, y_, z_, x : ℝ`. -/
theorem not_paperGlobalStabilityMinors (P : LeslieGowerParams) (x_ y_ z_ x : ℝ) :
    ¬ (0 < P.paperMinorP₁ x_ y_ z_ x ∧ 0 < P.paperMinorP₂ x_ y_ z_ x ∧
      0 < P.paperMinorP₃ x_ y_ z_ x) := by
  rintro ⟨hP₁, hP₂, hP₃⟩
  let Q := P.paperQuadraticMatrix x_ y_ z_ x
  have hsym10 : Q 1 0 = Q 0 1 := by simp [Q, paperQuadraticMatrix_def, weightedLyapunovMatrix_def]
  have hsym20 : Q 2 0 = Q 0 2 := by simp [Q, paperQuadraticMatrix_def, weightedLyapunovMatrix_def]
  have hsym21 : Q 2 1 = Q 1 2 := by simp [Q, paperQuadraticMatrix_def, weightedLyapunovMatrix_def]
  have hP₁_eq : P.paperMinorP₁ x_ y_ z_ x = Q 0 0 := rfl
  have hP₂_eq : P.paperMinorP₂ x_ y_ z_ x = Q 0 0 * Q 1 1 - Q 0 1 ^ 2 := rfl
  have hP₃_eq : P.paperMinorP₃ x_ y_ z_ x =
      Q 0 0 * Q 1 1 * Q 2 2 + 2 * Q 1 2 * Q 0 2 * Q 0 1 -
        Q 0 0 * Q 1 2 ^ 2 - Q 1 1 * Q 0 2 ^ 2 - Q 2 2 * Q 0 1 ^ 2 := by
    rw [paperMinorP₃_def]
    change Q.det = _
    rw [Matrix.det_fin_three, hsym10, hsym20, hsym21]; ring
  have hnull : Q 1 1 + Q 2 2 - 2 * Q 1 2 = 0 := by
    have hn := P.paperQuadraticMatrix_nullVec x_ y_ z_ x
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, vec_three_zero, vec_three_one,
      vec_three_two] at hn
    change 0 * _ + 1 * (Q 1 0 * 0 + Q 1 1 * 1 + Q 1 2 * -1) +
      -1 * (Q 2 0 * 0 + Q 2 1 * 1 + Q 2 2 * -1) = 0 at hn
    rw [hsym21] at hn; linarith
  have hid := sylvester_fin_three_identity (A := Q 0 0) (B := Q 1 1) (C := Q 2 2)
    (F := Q 1 2) (G := Q 0 2) (H := Q 0 1) (v₀ := 0) (v₁ := 1) (v₂ := -1)
  have hq : Q 0 0 * 0 ^ 2 + Q 1 1 * 1 ^ 2 + Q 2 2 * (-1) ^ 2 + 2 * Q 0 1 * 0 * 1 +
      2 * Q 0 2 * 0 * -1 + 2 * Q 1 2 * 1 * -1 = Q 1 1 + Q 2 2 - 2 * Q 1 2 := by ring
  rw [hq, hnull, mul_zero] at hid
  rw [← hP₂_eq, ← hP₃_eq, ← hP₁_eq] at hid
  have hs1 : 0 ≤ P.paperMinorP₂ x_ y_ z_ x *
      (P.paperMinorP₁ x_ y_ z_ x * 0 + Q 0 1 * 1 + Q 0 2 * -1) ^ 2 :=
    mul_nonneg hP₂.le (sq_nonneg _)
  have hs2 : 0 ≤ (P.paperMinorP₂ x_ y_ z_ x * 1 +
      (P.paperMinorP₁ x_ y_ z_ x * Q 1 2 - Q 0 2 * Q 0 1) * -1) ^ 2 :=
    sq_nonneg _
  have hs3 : 0 < P.paperMinorP₁ x_ y_ z_ x * P.paperMinorP₃ x_ y_ z_ x * (-1) ^ 2 := by
    nlinarith [mul_pos hP₁ hP₃]
  linarith

end LeslieGowerParams

/-- Concrete Section 5.2 witness on `paramGlobalLaSalle` at `E_* = (1, 1, 1)`: the first two
principal minors `P₁` and `P₂` are strictly positive, while `P₃ = 0`. -/
theorem paramGlobalLaSalle_paperMinors_witness :
    0 < paramGlobalLaSalle.paperMinorP₁ 1 1 1 1 ∧
      0 < paramGlobalLaSalle.paperMinorP₂ 1 1 1 1 ∧
      paramGlobalLaSalle.paperMinorP₃ 1 1 1 1 = 0 := by
  rw [LeslieGowerParams.paperMinorP₁_def, LeslieGowerParams.paperMinorP₂_def,
    LeslieGowerParams.paperMinorP₃_def, Matrix.det_fin_three]
  simp only [LeslieGowerParams.paperQuadraticMatrix_def,
    LeslieGowerParams.weightedLyapunovMatrix_def, Matrix.of_apply, vec_three_zero, vec_three_one,
    vec_three_two, paramGlobalLaSalle_b₁, paramGlobalLaSalle_c₁, paramGlobalLaSalle_c₂,
    paramGlobalLaSalle_c₃, paramGlobalLaSalle_k₁, paramGlobalLaSalle_k₂, paramGlobalLaSalle_p]
  norm_num

/-- Concrete Section 5.2 witness on `paramGlobalWeighted` at `E_* = (1, 1, 1)`: the first two
principal minors `P₁` and `P₂` are strictly positive, while `P₃ < 0`. -/
theorem paramGlobalWeighted_paperMinors_witness :
    0 < paramGlobalWeighted.paperMinorP₁ 1 1 1 1 ∧
      0 < paramGlobalWeighted.paperMinorP₂ 1 1 1 1 ∧
      paramGlobalWeighted.paperMinorP₃ 1 1 1 1 < 0 := by
  rw [LeslieGowerParams.paperMinorP₁_def, LeslieGowerParams.paperMinorP₂_def,
    LeslieGowerParams.paperMinorP₃_def, Matrix.det_fin_three]
  simp only [LeslieGowerParams.paperQuadraticMatrix_def,
    LeslieGowerParams.weightedLyapunovMatrix_def, Matrix.of_apply, vec_three_zero, vec_three_one,
    vec_three_two, paramGlobalWeighted_b₁, paramGlobalWeighted_c₁, paramGlobalWeighted_c₂,
    paramGlobalWeighted_c₃, paramGlobalWeighted_k₁, paramGlobalWeighted_k₂, paramGlobalWeighted_p]
  norm_num

end Papers.arxiv_1706_09144
