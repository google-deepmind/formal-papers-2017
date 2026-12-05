module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyamal Kumar Hui, Rajendra Prasad, Tanumoy
   Pal, "Ricci Solitons on submanifolds of $(LCS)_n$-Manifolds", arXiv:1707.06815v1,
   https://arxiv.org/abs/1707.06815. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1707_06815.DeSitterModel
public import Papers.arxiv_1707_06815.RicciSolitons

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Concrete de Sitter Submanifold Soliton Witnesses and Discrepancy Counterexamples

Instantiates the submanifold and Ricci soliton theory of $(LCS)_n$-manifolds on smooth flat-sliced
de Sitter spacetimes (`deSitterMetric`, `deSitterLCS`, `semiRiemannianSubmanifold_deSitterSlice`) in
standard Lean axioms, providing both intended-domain witnesses for all main results and
counterexamples for the three mathematical formula/statement discrepancies recorded in `README.md`:

* **Slice submanifold properties**: for every `k < d` and `c ≠ 0`,
  `semiRiemannianSubmanifold_deSitterSlice hkd c` is $\xi$-tangent (`isXiTangent_deSitterSlice`) and
  invariant (`isInvariantSubmanifold_deSitterSlice`) with tangential characteristic field
  `deSitterXi k` (`xiSub_deSitterSlice`); for `k = 0 < d`, the $1$-dimensional timelike worldline
  slice is simultaneously invariant and anti-invariant
  (`isAntiInvariantSubmanifold_deSitterSlice_zero`) and carries a steady Ricci soliton under both
  the Levi-Civita connection and the induced quarter-symmetric metric connection
  (`isRicciSoliton_deSitterSlice_zero`, `isRicciSolitonFor_qsmc_deSitterSlice_zero`).
* **3-dimensional Lorentzian quarter-symmetric Ricci solitons in 4D de Sitter spacetime**: for
  `k = 2 < d` and every `c ≠ 0`, the $3$-dimensional Lorentzian slice (`dim = 3`, signature
  `(2, 1)`) carries a Ricci soliton `(deSitterMetric 2 c, S.xiSub B, 2 * c * (1 - c))` with respect
  to the induced quarter-symmetric metric connection (`isRicciSolitonFor_qsmc_deSitterSlice_two`),
  realizing shrinking (`c = 2`, `λ = -4`), steady (`c = 1`, `λ = 0`), and expanding (`c = 1/2`,
  `λ = 1/2`) regimes with genuinely non-Killing potential vector field whenever `c ≠ 1`
  (`not_isKillingField_qsmc_deSitterSlice_two`).
* **Joint intended-domain witnesses in 4-dimensional de Sitter $(LCS)_4$ (`d = 3`)**:
  `exists_invariant_qsmc_shrinking_soliton_witness`,
  `exists_invariant_qsmc_expanding_soliton_witness`, and
  `exists_worldline_all_regimes_witness` verify that the hypotheses of all main theorems are jointly
  inhabited on smooth curved Lorentzian spacetimes satisfying $n = 4 > 2$ and $m < n$.
* **Source discrepancy counterexamples on 4-dimensional de Sitter $(LCS)_4$ (`d = 3`)**:
  `counterexample_eq_2_16_sign`, `counterexample_thm_3_2_steady_worldline`,
  `counterexample_thm_3_2_reversed_sign`, and `counterexample_eq_4_7_and_4_8_constant_shift`
  certify the exact mathematical discrepancies documented in `README.md`.

## Main declarations

* `Papers.arxiv_1707_06815.isXiTangent_deSitterSlice`, `xiSub_deSitterSlice`,
  `etaSub_deSitterSlice_apply`, `isInvariantSubmanifold_deSitterSlice`,
  `isAntiInvariantSubmanifold_deSitterSlice_zero`
* `Papers.arxiv_1707_06815.isRicciSoliton_deSitterSlice_zero`,
  `isRicciSolitonFor_qsmc_deSitterSlice_zero`, `not_isRicciSoliton_deSitterSlice_of_pos`,
  `isRicciSolitonFor_qsmc_deSitterSlice_two`, `not_isKillingField_qsmc_deSitterSlice_two`
* `Papers.arxiv_1707_06815.exists_invariant_qsmc_shrinking_soliton_witness`,
  `exists_invariant_qsmc_expanding_soliton_witness`, `exists_worldline_all_regimes_witness`
* `Papers.arxiv_1707_06815.counterexample_eq_2_16_sign`,
  `counterexample_thm_3_2_steady_worldline`, `counterexample_thm_3_2_reversed_sign`,
  `counterexample_eq_4_7_and_4_8_constant_shift`

## Source correspondence

* Section 2, Eq. (2.16) of `arXiv:1707.06815v1`: `counterexample_eq_2_16_sign`.
* Section 3, Theorems 3.1–3.4 of `arXiv:1707.06815v1`: `exists_worldline_all_regimes_witness`,
  `counterexample_thm_3_2_steady_worldline`, `counterexample_thm_3_2_reversed_sign`.
* Section 4, Eqs. (4.7)–(4.8) and Theorems 4.1–4.2 of `arXiv:1707.06815v1`:
  `exists_invariant_qsmc_shrinking_soliton_witness`,
  `exists_invariant_qsmc_expanding_soliton_witness`,
  `counterexample_eq_4_7_and_4_8_constant_shift`.
* Section 5, Theorem 5.1 of `arXiv:1707.06815v1`: `exists_invariant_qsmc_shrinking_soliton_witness`
  and `exists_worldline_all_regimes_witness`.

## Formalization notes

Provides compiling smooth counterexamples on 4-dimensional flat-sliced de Sitter spacetime
(`deSitterLCS (d := 3)`) for Eq. (2.16), Theorem 3.2, and Eqs. (4.7)–(4.8) of `arXiv:1707.06815v1`
(see `README.md`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold Module TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1707_06815

/-! ### 1. Slice Submanifold Structure and Ricci Soliton Classification -/

section DeSitterSliceStructure

/-- Every isometric slice submanifold `semiRiemannianSubmanifold_deSitterSlice hkd c` (`c ≠ 0`) is
$\xi$-tangent with respect to `deSitterLCSBase d hc`. -/
theorem isXiTangent_deSitterSlice {k d : ℕ} (hkd : k < d) {c : ℝ} (hc : c ≠ 0) :
    IsXiTangent (deSitterLCSBase d hc) (semiRiemannianSubmanifold_deSitterSlice hkd c) := by
  rw [isXiTangent_def]
  intro p
  rw [(semiRiemannianSubmanifold_deSitterSlice hkd c).mem_tangentSubspace_iff]
  refine ⟨deSitterXi k p, ?_⟩
  rw [deSitterLCSBase_ξ]
  exact mfderiv_deSitterSliceMap_deSitterXi hkd p

/-- Tangential characteristic vector field on `semiRiemannianSubmanifold_deSitterSlice hkd c`
coincides with `deSitterXi k`. -/
@[simp, grind =]
theorem xiSub_deSitterSlice {k d : ℕ} (hkd : k < d) {c : ℝ} (hc : c ≠ 0) :
    (semiRiemannianSubmanifold_deSitterSlice hkd c).xiSub (deSitterLCSBase d hc) =
      deSitterXi k := by
  funext p
  rw [(semiRiemannianSubmanifold_deSitterSlice hkd c).xiSub_def, deSitterLCSBase_ξ,
    ← mfderiv_deSitterSliceMap_deSitterXi hkd p]
  exact (semiRiemannianSubmanifold_deSitterSlice hkd c).tanProj_mfderiv p (deSitterXi k p)

/-- Submanifold $1$-form `etaSub` on `semiRiemannianSubmanifold_deSitterSlice hkd c` coincides with
`(deSitterLCSBase k hc).η`. -/
@[grind =]
theorem etaSub_deSitterSlice_apply {k d : ℕ} (hkd : k < d) {c : ℝ} (hc : c ≠ 0)
    (p : ℝ × EuclideanSpace ℝ (Fin k))
    (u : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) p) :
    (semiRiemannianSubmanifold_deSitterSlice hkd c).etaSub (deSitterLCSBase d hc) p u =
      (deSitterLCSBase k hc).η p u := by
  rw [etaSub_apply_eq_η (S := semiRiemannianSubmanifold_deSitterSlice hkd c) p u]
  exact deSitterSliceMap_η hkd hc p u

/-- Every isometric slice submanifold `semiRiemannianSubmanifold_deSitterSlice hkd c` (`c ≠ 0`) is
an invariant submanifold of `deSitterLCSBase d hc`. -/
theorem isInvariantSubmanifold_deSitterSlice {k d : ℕ} (hkd : k < d) {c : ℝ} (hc : c ≠ 0) :
    IsInvariantSubmanifold (deSitterLCSBase d hc)
      (semiRiemannianSubmanifold_deSitterSlice hkd c) := by
  rw [isInvariantSubmanifold_def]
  refine ⟨isXiTangent_deSitterSlice hkd hc, fun p u ↦ ?_⟩
  rw [deSitterSliceMap_φ hkd hc p u]
  exact (semiRiemannianSubmanifold_deSitterSlice hkd c).mfderiv_mem_tangentSubspace p _

/-- The $1$-dimensional timelike worldline slice (`k = 0 < d`) is an anti-invariant submanifold of
`deSitterLCSBase d hc` for every `c ≠ 0`. -/
theorem isAntiInvariantSubmanifold_deSitterSlice_zero {d : ℕ} (h0d : 0 < d) {c : ℝ} (hc : c ≠ 0) :
    IsAntiInvariantSubmanifold (deSitterLCSBase d hc)
      (semiRiemannianSubmanifold_deSitterSlice h0d c) := by
  rw [isAntiInvariantSubmanifold_def]
  intro p u
  rw [deSitterSliceMap_φ_zero h0d hc p u]
  exact Submodule.zero_mem _

/-- On the $1$-dimensional timelike worldline slice (`k = 0 < d`),
`(deSitterMetric 0 c, S₀.xiSub (deSitterLCSBase d hc), 0)` is a steady Levi-Civita Ricci soliton for
every `c ≠ 0`. -/
theorem isRicciSoliton_deSitterSlice_zero {d : ℕ} (h0d : 0 < d) {c : ℝ} (hc : c ≠ 0) :
    let S₀ := semiRiemannianSubmanifold_deSitterSlice h0d c
    IsRicciSoliton (deSitterMetric 0 c) (S₀.xiSub (deSitterLCSBase d hc)) 0 := by
  intro S₀
  rw [isRicciSoliton_iff_forall]
  intro p u v
  rw [lieDerivMetric_xiSub_of_antiInvariant (isAntiInvariantSubmanifold_deSitterSlice_zero h0d hc)
      (isXiTangent_deSitterSlice h0d hc) p u v,
    ricciTensor_deSitterMetric 0 c p u v]
  ring

/-- On the $1$-dimensional timelike worldline slice (`k = 0 < d`),
`(deSitterMetric 0 c, S₀.xiSub (deSitterLCSBase d hc), 0)` is also a steady Ricci soliton with
respect to the induced quarter-symmetric metric connection for every `c ≠ 0`. -/
theorem isRicciSolitonFor_qsmc_deSitterSlice_zero {d : ℕ} (h0d : 0 < d) {c : ℝ} (hc : c ≠ 0) :
    let B := deSitterLCSBase d hc
    let S₀ := semiRiemannianSubmanifold_deSitterSlice h0d c
    IsRicciSolitonFor (deSitterMetric 0 c) (S₀.inducedConnection B.qsmcConnection)
      (S₀.xiSub B) 0 := by
  intro B S₀
  rw [isRicciSolitonFor_def]
  intro p u v
  have hanti := isAntiInvariantSubmanifold_deSitterSlice_zero h0d hc
  rw [lieDerivMetric_inducedQsmc_xiSub_of_antiInvariant hanti (isXiTangent_deSitterSlice h0d hc),
    ricciTensor_inducedQsmc_eq_leviCivita_of_antiInvariant hanti,
    ricciTensor_deSitterMetric 0 c p u v]
  ring

/-- No positive-spatial-dimension de Sitter slice (`0 < k < d`, total dimension `k + 1 ≥ 2`) admits
a Levi-Civita Ricci soliton along `xiSub` for any `c ≠ 0` and any soliton constant `lam : ℝ`. -/
theorem not_isRicciSoliton_deSitterSlice_of_pos {k d : ℕ} (hk : 0 < k) (hkd : k < d) {c : ℝ}
    (hc : c ≠ 0) (lam : ℝ) :
    ¬ IsRicciSoliton (deSitterMetric k c)
      ((semiRiemannianSubmanifold_deSitterSlice hkd c).xiSub (deSitterLCSBase d hc)) lam := by
  intro hsol
  let hinv := isInvariantSubmanifold_deSitterSlice hkd hc
  have hsol' : IsRicciSoliton (deSitterMetric k c) (hinv.inducedLCSBase).ξ lam := by
    rwa [inducedLCSBase_ξ]
  have hdim := finrank_tangentSpace_eq_one_of_lcs_ricciSoliton hinv.inducedLCSBase hsol' (0, 0)
  rw [TauCeti.finrank_tangentSpace, finrank_deSitterSpace] at hdim
  omega

/-- **3-dimensional Lorentzian quarter-symmetric Ricci soliton family**: for every `2 < d` and
`c ≠ 0`, the $3$-dimensional Lorentzian de Sitter slice (`k = 2`) carries a Ricci soliton
`(deSitterMetric 2 c, S₂.xiSub (deSitterLCSBase d hc), 2 * c * (1 - c))` with respect to the
induced quarter-symmetric metric connection. -/
theorem isRicciSolitonFor_qsmc_deSitterSlice_two {d : ℕ} (h2d : 2 < d) {c : ℝ} (hc : c ≠ 0) :
    let B := deSitterLCSBase d hc
    let S₂ := semiRiemannianSubmanifold_deSitterSlice h2d c
    IsRicciSolitonFor (deSitterMetric 2 c) (S₂.inducedConnection B.qsmcConnection)
      (S₂.xiSub B) (2 * c * (1 - c)) := by
  intro B S₂
  rw [isRicciSolitonFor_def]
  intro p u v
  have hinv := isInvariantSubmanifold_deSitterSlice h2d hc
  rw [lieDerivMetric_inducedQsmc_xiSub hinv p u v, ricciTensor_inducedQsmc_eq hinv p u v,
    ricciTensor_deSitterMetric 2 c p u v, finrank_deSitterSpace 2]
  have hα : B.α (deSitterSliceMap h2d p) = c := deSitterLCSBase_α d hc _
  rw [hα]
  push_cast
  ring

/-- Whenever `c ≠ 1`, the characteristic vector field on the $3$-dimensional Lorentzian slice
(`k = 2 < d`) is **not** a Killing field with respect to the induced quarter-symmetric metric
connection. -/
theorem not_isKillingField_qsmc_deSitterSlice_two {d : ℕ} (h2d : 2 < d) {c : ℝ} (hc : c ≠ 0)
    (hc1 : c ≠ 1) :
    let B := deSitterLCSBase d hc
    let S₂ := semiRiemannianSubmanifold_deSitterSlice h2d c
    ¬ (deSitterMetric 2 c).IsKillingField (S₂.inducedConnection B.qsmcConnection)
      (S₂.xiSub B) := by
  intro B S₂ hkill
  rw [ContMDiffNondegenerateMetric.isKillingField_def] at hkill
  let p : ℝ × EuclideanSpace ℝ (Fin 2) := (0, 0)
  let e₀ : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) p :=
    (deSitterModelEquiv 2 p).symm (0, EuclideanSpace.basisFun (Fin 2) ℝ 0)
  have hzero : (deSitterMetric 2 c).lieDerivMetric (S₂.inducedConnection B.qsmcConnection)
      (S₂.xiSub B) p e₀ e₀ = 0 := by
    rw [hkill p]; rfl
  have hinv := isInvariantSubmanifold_deSitterSlice h2d hc
  rw [lieDerivMetric_inducedQsmc_xiSub hinv p e₀ e₀, etaSub_deSitterSlice_apply h2d hc p e₀,
    deSitterLCSBase_η_apply, deSitterMetric_apply] at hzero
  have hα : B.α (deSitterSliceMap h2d p) = c := deSitterLCSBase_α d hc _
  have he₀ : deSitterModelEquiv 2 p e₀ = (0, EuclideanSpace.basisFun (Fin 2) ℝ 0) :=
    (deSitterModelEquiv 2 p).apply_symm_apply _
  have hin : inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 1 := by
    rw [orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal]
    simp
  have hp1 : p.1 = 0 := rfl
  rw [hα, he₀, hp1, hin] at hzero
  simp only [mul_zero, Real.exp_zero, mul_one, neg_zero, zero_add, add_zero] at hzero
  have hc_eq : c = 1 := by linarith
  exact hc1 hc_eq

end DeSitterSliceStructure

/-! ### 2. Concrete Intended-Domain Joint Non-Vacuity Witnesses in 4D de Sitter $(LCS)_4$ -/

section IntendedDomainWitnesses

/-- **3D Lorentzian shrinking quarter-symmetric Ricci soliton witness in 4D de Sitter $(LCS)_4$**:
at spatial dimensions `k = 2 < d = 3` and Hubble parameter `c = 2`, the smooth $3$-dimensional
Lorentzian invariant submanifold $M_3 \hookrightarrow dS_4$ carries a shrinking quarter-symmetric
Ricci soliton (`λ = -4 < 0`) whose characteristic vector field is non-Killing and whose Levi-Civita
metric is $\eta$-Einstein. -/
theorem exists_invariant_qsmc_shrinking_soliton_witness :
    ∃ (L : LCSStructure (deSitterMetric 3 2))
      (S : SemiRiemannianSubmanifold (deSitterMetric 3 2) (deSitterMetric 2 2)
        (deSitterSliceMap (by decide : 2 < 3)))
      (lam : ℝ),
      Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = 3 ∧
      IsLorentzianMetric 2 (deSitterMetric 2 2) ∧
      ¬ L.toLCSBaseStructure.IsLPSasakian ∧
      IsInvariantSubmanifold L.toLCSBaseStructure S ∧
      IsRicciSolitonFor (deSitterMetric 2 2) (S.inducedConnection L.qsmcConnection)
        (S.xiSub L.toLCSBaseStructure) lam ∧
      IsShrinkingSoliton lam ∧
      ¬ (deSitterMetric 2 2).IsKillingField (S.inducedConnection L.qsmcConnection)
        (S.xiSub L.toLCSBaseStructure) ∧
      IsEtaEinstein (deSitterMetric 2 2) (deSitterMetric 2 2).leviCivitaConnection
        (S.etaSub L.toLCSBaseStructure) := by
  have hc : (2 : ℝ) ≠ 0 := by norm_num
  have hc1 : (2 : ℝ) ≠ 1 := by norm_num
  have hd : 2 ≤ 3 := by decide
  have h23 : 2 < 3 := by decide
  let L := deSitterLCS hd hc
  let S := semiRiemannianSubmanifold_deSitterSlice h23 2
  have hL : L.toLCSBaseStructure = deSitterLCSBase 3 hc := deSitterLCS_toLCSBaseStructure hd hc
  have hinv : IsInvariantSubmanifold L.toLCSBaseStructure S := by
    rw [hL]
    exact isInvariantSubmanifold_deSitterSlice h23 hc
  have hsol : IsRicciSolitonFor (deSitterMetric 2 2) (S.inducedConnection L.qsmcConnection)
      (S.xiSub L.toLCSBaseStructure) (-4) := by
    rw [hL]
    have h := isRicciSolitonFor_qsmc_deSitterSlice_two h23 hc
    dsimp only at h
    have hlam : (2 : ℝ) * 2 * (1 - 2) = -4 := by norm_num
    rwa [hlam] at h
  have hnkill : ¬ (deSitterMetric 2 2).IsKillingField (S.inducedConnection L.qsmcConnection)
      (S.xiSub L.toLCSBaseStructure) := by
    rw [hL]
    exact not_isKillingField_qsmc_deSitterSlice_two h23 hc hc1
  refine ⟨L, S, -4, finrank_deSitterSpace 2, isLorentzianMetric_deSitterMetric 2 2, ?_, hinv,
    hsol, by simp [isShrinkingSoliton_iff], hnkill,
    etaEinstein_of_invariant_qsmc_ricciSoliton L S hinv hsol⟩
  rw [LCSBaseStructure.isLPSasakian_iff]
  intro hall
  have h0 := hall (0, 0)
  rw [hL, deSitterLCSBase_α] at h0
  norm_num at h0

/-- **3D Lorentzian expanding quarter-symmetric Ricci soliton witness in 4D de Sitter $(LCS)_4$**:
at spatial dimensions `k = 2 < d = 3` and Hubble parameter `c = 1 / 2`, the smooth $3$-dimensional
Lorentzian invariant submanifold $M_3 \hookrightarrow dS_4$ carries an expanding quarter-symmetric
Ricci soliton (`λ = 1 / 2 > 0`) with non-Killing potential vector field. -/
theorem exists_invariant_qsmc_expanding_soliton_witness :
    ∃ (L : LCSStructure (deSitterMetric 3 (1 / 2)))
      (S : SemiRiemannianSubmanifold (deSitterMetric 3 (1 / 2)) (deSitterMetric 2 (1 / 2))
        (deSitterSliceMap (by decide : 2 < 3)))
      (lam : ℝ),
      Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = 3 ∧
      IsInvariantSubmanifold L.toLCSBaseStructure S ∧
      IsRicciSolitonFor (deSitterMetric 2 (1 / 2)) (S.inducedConnection L.qsmcConnection)
        (S.xiSub L.toLCSBaseStructure) lam ∧
      IsExpandingSoliton lam ∧
      ¬ (deSitterMetric 2 (1 / 2)).IsKillingField (S.inducedConnection L.qsmcConnection)
        (S.xiSub L.toLCSBaseStructure) ∧
      IsEtaEinstein (deSitterMetric 2 (1 / 2)) (deSitterMetric 2 (1 / 2)).leviCivitaConnection
        (S.etaSub L.toLCSBaseStructure) := by
  have hc : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hc1 : (1 / 2 : ℝ) ≠ 1 := by norm_num
  have hd : 2 ≤ 3 := by decide
  have h23 : 2 < 3 := by decide
  let L := deSitterLCS hd hc
  let S := semiRiemannianSubmanifold_deSitterSlice h23 (1 / 2)
  have hL : L.toLCSBaseStructure = deSitterLCSBase 3 hc := deSitterLCS_toLCSBaseStructure hd hc
  have hinv : IsInvariantSubmanifold L.toLCSBaseStructure S := by
    rw [hL]
    exact isInvariantSubmanifold_deSitterSlice h23 hc
  have hsol : IsRicciSolitonFor (deSitterMetric 2 (1 / 2)) (S.inducedConnection L.qsmcConnection)
      (S.xiSub L.toLCSBaseStructure) (1 / 2) := by
    rw [hL]
    have h := isRicciSolitonFor_qsmc_deSitterSlice_two h23 hc
    dsimp only at h
    have hlam : (2 : ℝ) * (1 / 2) * (1 - 1 / 2) = 1 / 2 := by norm_num
    rwa [hlam] at h
  have hnkill : ¬ (deSitterMetric 2 (1 / 2)).IsKillingField (S.inducedConnection L.qsmcConnection)
      (S.xiSub L.toLCSBaseStructure) := by
    rw [hL]
    exact not_isKillingField_qsmc_deSitterSlice_two h23 hc hc1
  exact ⟨L, S, 1 / 2, finrank_deSitterSpace 2, hinv, hsol, by simp [isExpandingSoliton_iff],
    hnkill, etaEinstein_of_invariant_qsmc_ricciSoliton L S hinv hsol⟩

/-- **Joint worldline witness in 4D de Sitter $(LCS)_4$**: at `k = 0 < d = 3` and `c = 1`, the
timelike worldline slice in smooth $4$-dimensional de Sitter spacetime jointly inhabits the
hypotheses and conclusions of all invariant and anti-invariant submanifold Ricci soliton theorems
under both the Levi-Civita connection and the induced quarter-symmetric metric connection. -/
theorem exists_worldline_all_regimes_witness :
    ∃ (L : LCSStructure (deSitterMetric 3 1))
      (S₀ : SemiRiemannianSubmanifold (deSitterMetric 3 1) (deSitterMetric 0 1)
        (deSitterSliceMap (by decide : 0 < 3))),
      IsInvariantSubmanifold L.toLCSBaseStructure S₀ ∧
      IsAntiInvariantSubmanifold L.toLCSBaseStructure S₀ ∧
      IsRicciSoliton (deSitterMetric 0 1) (S₀.xiSub L.toLCSBaseStructure) 0 ∧
      IsRicciSolitonFor (deSitterMetric 0 1) (S₀.inducedConnection L.qsmcConnection)
        (S₀.xiSub L.toLCSBaseStructure) 0 ∧
      (IsEtaEinstein (deSitterMetric 0 1) (deSitterMetric 0 1).leviCivitaConnection
        (S₀.etaSub L.toLCSBaseStructure) ∧ S₀.IsMinimal) ∧
      (Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 0)) = 1 ∧ IsSteadySoliton 0) ∧
      (IsEinstein (deSitterMetric 0 1) (deSitterMetric 0 1).leviCivitaConnection ∧
        (deSitterMetric 0 1).IsKillingField (deSitterMetric 0 1).leviCivitaConnection
          (S₀.xiSub L.toLCSBaseStructure)) := by
  have hc : (1 : ℝ) ≠ 0 := one_ne_zero
  have hd : 2 ≤ 3 := by decide
  have h03 : 0 < 3 := by decide
  let L := deSitterLCS hd hc
  let S₀ := semiRiemannianSubmanifold_deSitterSlice h03 1
  have hL : L.toLCSBaseStructure = deSitterLCSBase 3 hc := deSitterLCS_toLCSBaseStructure hd hc
  have hinv : IsInvariantSubmanifold L.toLCSBaseStructure S₀ := by
    rw [hL]
    exact isInvariantSubmanifold_deSitterSlice h03 hc
  have hanti : IsAntiInvariantSubmanifold L.toLCSBaseStructure S₀ := by
    rw [hL]
    exact isAntiInvariantSubmanifold_deSitterSlice_zero h03 hc
  have hsolLC : IsRicciSoliton (deSitterMetric 0 1) (S₀.xiSub L.toLCSBaseStructure) 0 := by
    rw [hL]
    exact isRicciSoliton_deSitterSlice_zero h03 hc
  have hsolQ : IsRicciSolitonFor (deSitterMetric 0 1) (S₀.inducedConnection L.qsmcConnection)
      (S₀.xiSub L.toLCSBaseStructure) 0 := by
    rw [hL]
    exact isRicciSolitonFor_qsmc_deSitterSlice_zero h03 hc
  exact ⟨L, S₀, hinv, hanti, hsolLC, hsolQ,
    etaEinstein_and_minimal_of_invariant_ricciSoliton L S₀ hinv hsolLC,
    finrank_eq_one_and_steady_of_invariant_ricciSoliton L S₀ hinv hsolLC,
    einstein_and_killing_of_antiInvariant_ricciSoliton L S₀ hanti hsolLC⟩

end IntendedDomainWitnesses

/-! ### 3. Compiling Counterexamples for Source Discrepancies -/

section SourceDiscrepancyCounterexamples

/-- **Counterexample to printed Eq. (2.16) of `arXiv:1707.06815v1`**: on smooth $4$-dimensional
flat-sliced de Sitter spacetime `L = deSitterLCS (d := 3) (by decide) one_ne_zero` ($n = 4 > 2$,
Lorentzian signature $(3, 1)$, $\alpha \equiv 1 \neq 0$, $\rho \equiv 0$), at $p = (0, 0)$ with
$u = \xi_p$ and spacelike unit vector $v = w = (0, e_0)$, the Levi-Civita curvature tensor satisfies
$\widetilde{R}_p(u, v)w \neq \phi_p(\widetilde{R}_p(u, v)w) +
(\alpha(p)^2 - \rho(p))(g_p(v, w)\eta_p(u) - g_p(u, w)\eta_p(v))\xi_p$
(the left-hand side equals $+\xi_p$, whereas the printed right-hand side equals $-\xi_p$). -/
theorem counterexample_eq_2_16_sign :
    let L := deSitterLCS (d := 3) (by decide) (one_ne_zero : (1 : ℝ) ≠ 0)
    let B := L.toLCSBaseStructure
    let g := deSitterMetric 3 1
    ∃ (p : ℝ × EuclideanSpace ℝ (Fin 3))
      (u v w : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) p),
      g.leviCivitaConnection.curvatureTensor p u v w ≠
        B.φ p (g.leviCivitaConnection.curvatureTensor p u v w) +
          (B.α p ^ 2 - B.ρ p) • ((g p v w * B.η p u - g p u w * B.η p v) • B.ξ p) := by
  intro L B g
  have hB : B = deSitterLCSBase 3 one_ne_zero :=
    deSitterLCS_toLCSBaseStructure (by decide) one_ne_zero
  let p : ℝ × EuclideanSpace ℝ (Fin 3) := (0, 0)
  let u : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) p := B.ξ p
  let v : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) p :=
    (deSitterModelEquiv 3 p).symm (0, EuclideanSpace.basisFun (Fin 3) ℝ 0)
  refine ⟨p, u, v, v, fun hbad ↦ ?_⟩
  have hgood := B.curvatureTensor_decomp p u v v
  have hηu : B.η p u = -1 := B.η_ξ p
  have hgv : g p v v = 1 := by
    rw [deSitterMetric_apply, ContinuousLinearEquiv.apply_symm_apply]
    have hp1 : p.1 = 0 := rfl
    have hin : inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ 0)
        (EuclideanSpace.basisFun (Fin 3) ℝ 0) = 1 := by
      rw [orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal]
      simp
    rw [hp1, hin]
    norm_num
  have hηv : B.η p v = 0 := by
    rw [hB, deSitterLCSBase_η_apply, ContinuousLinearEquiv.apply_symm_apply]
    norm_num
  have hguv : g p u v = 0 := by
    rw [B.metric_ξ_left, hηv]
  have hα : B.α p = 1 := by rw [hB]; exact deSitterLCSBase_α 3 one_ne_zero p
  have hρ : B.ρ p = 0 := by rw [hB]; exact deSitterLCSBase_ρ 3 one_ne_zero p
  change g.leviCivitaConnection.curvatureTensor p u v v = _ at hgood
  rw [hα, hρ, hηu, hgv, hηv, hguv] at hgood hbad
  have heq : (1 ^ 2 - (0 : ℝ)) • (((0 : ℝ) * 0 - 1 * (-1)) • B.ξ p) =
      (1 ^ 2 - (0 : ℝ)) • (((1 : ℝ) * (-1) - 0 * 0) • B.ξ p) :=
    add_left_cancel (hgood.symm.trans hbad)
  have h1 : (1 ^ 2 - (0 : ℝ)) • (((0 : ℝ) * 0 - 1 * (-1)) • B.ξ p) = (1 : ℝ) • B.ξ p := by
    rw [smul_smul]; norm_num
  have h2 : (1 ^ 2 - (0 : ℝ)) • (((1 : ℝ) * (-1) - 0 * 0) • B.ξ p) = (-1 : ℝ) • B.ξ p := by
    rw [smul_smul]; norm_num
  rw [h1, h2] at heq
  have hsub : ((1 : ℝ) - (-1 : ℝ)) • B.ξ p = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr heq
  norm_num at hsub
  exact B.ξ_ne_zero p hsub

/-- **Counterexample to printed Theorem 3.2 of `arXiv:1707.06815v1` ($m = 1$ worldline case)**: on
smooth $4$-dimensional de Sitter spacetime `L = deSitterLCS (d := 3) (by decide) one_ne_zero`, the
$1$-dimensional invariant worldline slice `S₀` carries a genuine Levi-Civita Ricci soliton with
$\alpha(\iota(p))^2 - \rho(\iota(p)) = 1 > 0$ everywhere, yet the soliton is steady ($\lambda = 0$)
and **not** expanding. -/
theorem counterexample_thm_3_2_steady_worldline :
    let L := deSitterLCS (d := 3) (by decide) (one_ne_zero : (1 : ℝ) ≠ 0)
    let S₀ := semiRiemannianSubmanifold_deSitterSlice (by decide : 0 < 3) 1
    IsInvariantSubmanifold L.toLCSBaseStructure S₀ ∧
      IsRicciSoliton (deSitterMetric 0 1) (S₀.xiSub L.toLCSBaseStructure) 0 ∧
      (∀ p : ℝ × EuclideanSpace ℝ (Fin 0),
        0 < L.α (deSitterSliceMap (by decide : 0 < 3) p) ^ 2 -
          L.ρ (deSitterSliceMap (by decide : 0 < 3) p)) ∧
      ¬ IsExpandingSoliton 0 := by
  intro L S₀
  have hL : L.toLCSBaseStructure = deSitterLCSBase 3 one_ne_zero :=
    deSitterLCS_toLCSBaseStructure (by decide) one_ne_zero
  refine ⟨by rw [hL]; exact isInvariantSubmanifold_deSitterSlice (by decide : 0 < 3) one_ne_zero,
    by rw [hL]; exact isRicciSoliton_deSitterSlice_zero (by decide : 0 < 3) one_ne_zero,
    fun p ↦ ?_, by simp [isExpandingSoliton_iff]⟩
  rw [hL, deSitterLCSBase_α, deSitterLCSBase_ρ]
  norm_num

/-- **Counterexample to printed Theorem 3.2 of `arXiv:1707.06815v1` ($m > 1$ sign reversal and
non-existence)**: on the $3$-dimensional invariant de Sitter slice (`k = 2 < d = 3`, $m = 3 > 1$,
$c = 1$) where $\alpha^2 - \rho = 1 > 0$, the soliton constant formula
$\lambda = -(m - 1)(\alpha^2 - \rho) = -2$ is shrinking (`¬ IsExpandingSoliton (-2)`), and no real
$\lambda$ yields a Levi-Civita Ricci soliton on $M_3$. -/
theorem counterexample_thm_3_2_reversed_sign :
    let L := deSitterLCS (d := 3) (by decide) (one_ne_zero : (1 : ℝ) ≠ 0)
    let S₂ := semiRiemannianSubmanifold_deSitterSlice (by decide : 2 < 3) 1
    let m : ℕ := Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2))
    let Δ : ℝ := L.α (deSitterSliceMap (by decide : 2 < 3) (0, 0)) ^ 2 -
      L.ρ (deSitterSliceMap (by decide : 2 < 3) (0, 0))
    let lam : ℝ := -(((m : ℝ) - 1) * Δ)
    1 < m ∧ 0 < Δ ∧ IsShrinkingSoliton lam ∧ ¬ IsExpandingSoliton lam ∧
      ∀ c' : ℝ, ¬ IsRicciSoliton (deSitterMetric 2 1) (S₂.xiSub L.toLCSBaseStructure) c' := by
  intro L S₂ m Δ lam
  have hL : L.toLCSBaseStructure = deSitterLCSBase 3 one_ne_zero :=
    deSitterLCS_toLCSBaseStructure (by decide) one_ne_zero
  have hm : m = 3 := finrank_deSitterSpace 2
  have hΔ : Δ = 1 := by
    dsimp only [Δ]
    rw [hL, deSitterLCSBase_α, deSitterLCSBase_ρ]
    norm_num
  have hlam : lam = -2 := by
    dsimp only [lam]
    rw [hm, hΔ]
    norm_num
  refine ⟨by omega, by linarith, ?_, ?_, fun c' ↦ ?_⟩
  · rw [hlam, isShrinkingSoliton_iff]; norm_num
  · rw [hlam, isExpandingSoliton_iff]; norm_num
  · rw [hL]
    exact not_isRicciSoliton_deSitterSlice_of_pos (by decide : 0 < 2) (by decide : 2 < 3)
      one_ne_zero c'

/-- **Counterexample to printed Eqs. (4.7) and (4.8) of `arXiv:1707.06815v1`**: on smooth
$4$-dimensional de Sitter spacetime `L = deSitterLCS (d := 3) (by decide) hc` ($c = 2$) and its
$3$-dimensional Lorentzian invariant slice `S₂` (`k = 2 < d = 3`, $m = 3$, $a = \mathrm{tr}(\phi_M)
= 2$, $\alpha \equiv 2$) carrying the shrinking quarter-symmetric Ricci soliton with $\lambda = -4$,
both the printed Eq. (4.7) right-hand side (which gives $4$ instead of $\overline{S}_p(v, v) = 3$)
and the printed Eq. (4.8) right-hand side (which gives $7$ instead of $S_p(v, v) = 8$) fail at
$p = (0, 0)$ for the unit spacelike tangent vector $v = (0, e_0)$. -/
theorem counterexample_eq_4_7_and_4_8_constant_shift :
    let hc : (2 : ℝ) ≠ 0 := by norm_num
    let L := deSitterLCS (d := 3) (by decide) hc
    let B := L.toLCSBaseStructure
    let gM := deSitterMetric 2 2
    let S₂ := semiRiemannianSubmanifold_deSitterSlice (by decide : 2 < 3) 2
    let m : ℝ := Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2))
    ∃ (hinv : IsInvariantSubmanifold B S₂)
      (p : ℝ × EuclideanSpace ℝ (Fin 2))
      (v : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) p),
      let a := LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) p)
        ((hinv.inducedLCSBase).φ p).toLinearMap
      IsRicciSolitonFor gM (S₂.inducedConnection L.qsmcConnection) (S₂.xiSub B) (-4) ∧
        (S₂.inducedConnection B.qsmcConnection).ricciTensor p v v ≠
          gM.leviCivitaConnection.ricciTensor p v v +
            (B.α (deSitterSliceMap (by decide : 2 < 3) p) * (1 - 2 * a) + a) * gM p v v +
            (B.α (deSitterSliceMap (by decide : 2 < 3) p) * (m - 2 * a) + a - 1) *
              S₂.etaSub B p v * S₂.etaSub B p v ∧
        gM.leviCivitaConnection.ricciTensor p v v ≠
          (2 * B.α (deSitterSliceMap (by decide : 2 < 3) p) * (a - 1) + 1 - a - (-4)) *
              gM p v v +
            (B.α (deSitterSliceMap (by decide : 2 < 3) p) * (2 * a - m - 1) + 2 - a) *
              S₂.etaSub B p v * S₂.etaSub B p v := by
  intro hc L B gM S₂ m
  have hB : B = deSitterLCSBase 3 hc := deSitterLCS_toLCSBaseStructure (by decide) hc
  have hinv : IsInvariantSubmanifold B S₂ := by
    rw [hB]
    exact isInvariantSubmanifold_deSitterSlice (by decide : 2 < 3) hc
  have hsol : IsRicciSolitonFor gM (S₂.inducedConnection L.qsmcConnection) (S₂.xiSub B) (-4) := by
    change IsRicciSolitonFor gM (S₂.inducedConnection B.qsmcConnection) (S₂.xiSub B) (-4)
    rw [hB]
    have h := isRicciSolitonFor_qsmc_deSitterSlice_two (by decide : 2 < 3) hc
    dsimp only at h
    have hlam : (2 : ℝ) * 2 * (1 - 2) = -4 := by norm_num
    rwa [hlam] at h
  let p : ℝ × EuclideanSpace ℝ (Fin 2) := (0, 0)
  let v : TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) p :=
    (deSitterModelEquiv 2 p).symm (0, EuclideanSpace.basisFun (Fin 2) ℝ 0)
  refine ⟨hinv, p, v, ?_⟩
  intro a
  have hgv : gM p v v = 1 := by
    rw [deSitterMetric_apply, ContinuousLinearEquiv.apply_symm_apply]
    have hp1 : p.1 = 0 := rfl
    have hin : inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 1 := by
      rw [orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal]
      simp
    rw [hp1, hin]
    norm_num
  have hηv : S₂.etaSub B p v = 0 := by
    rw [hB, etaSub_deSitterSlice_apply (by decide : 2 < 3) hc p v, deSitterLCSBase_η_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    norm_num
  have ha : a = 2 := by
    dsimp only [a]
    rw [trace_inducedLCSBase_φ hinv p, finrank_deSitterSpace 2]
    norm_num
  have hm : m = 3 := by
    dsimp only [m]
    rw [finrank_deSitterSpace 2]
    norm_num
  have hα : B.α (deSitterSliceMap (by decide : 2 < 3) p) = 2 := by
    rw [hB]
    exact deSitterLCSBase_α 3 hc _
  refine ⟨hsol, fun hbad12 ↦ ?_, fun hbad13 ↦ ?_⟩
  · have hgood12 := ricciTensor_inducedQsmc_expanded hinv p v v
    dsimp only at hgood12
    change (S₂.inducedConnection B.qsmcConnection).ricciTensor p v v =
      gM.leviCivitaConnection.ricciTensor p v v +
        (B.α (deSitterSliceMap (by decide : 2 < 3) p) * (1 - 2 * a) + a - 1) * gM p v v +
        (B.α (deSitterSliceMap (by decide : 2 < 3) p) * (m - 2 * a) + a - 1) *
          S₂.etaSub B p v * S₂.etaSub B p v at hgood12
    rw [hgood12, hgv, hηv, ha, hm, hα] at hbad12
    linarith
  · rw [ricciTensor_deSitterMetric 2 2 p v v, hgv, hηv, ha, hm, hα] at hbad13
    norm_num at hbad13

end SourceDiscrepancyCounterexamples

end Papers.arxiv_1707_06815
