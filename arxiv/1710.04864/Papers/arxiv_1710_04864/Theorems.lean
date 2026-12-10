module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. K. Panchal, Pravinkumar V. Dole, "Linear
   Canonical Transform On Boehmian Space", arXiv:1710.04864, https://arxiv.org/abs/1710.04864.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_04864.BoehmianLCT

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Main Theorems on the Linear Canonical Transform for Boehmians

Formalizes the special cases, Boehmian operations, and operational/continuity theorems from
S. K. Panchal and Pravinkumar V. Dole, *"Linear Canonical Transform On Boehmian Space"*
(`arXiv:1710.04864v1`, lines 61–62, 119–122, 160–181).
-/

public section
noncomputable section
namespace Papers.arxiv_1710_04864

open MeasureTheory Complex Filter Set Topology ContinuousLinearMap HarmonicAnalysis
open scoped Real ENNReal FourierTransform Convolution Matrix.SpecialLinearGroup ZeroAtInfty
open scoped BoundedContinuousFunction

/-! ### Special cases: Fractional Fourier and Fourier transforms -/

/-- Fractional Fourier matrix `[[cos θ, sin θ], [-sin θ, cos θ]]` in `SL(2, ℝ)`. -/
def frftSL (θ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![Real.cos θ, Real.sin θ], ![-Real.sin θ, Real.cos θ]], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show Real.cos θ * Real.cos θ - Real.sin θ * -Real.sin θ =
      Real.cos θ ^ 2 + Real.sin θ ^ 2 by ring, Real.cos_sq_add_sin_sq]⟩

theorem paramA_frftSL (θ : ℝ) : paramA (frftSL θ) = Real.cos θ := by
  rw [paramA_apply, frftSL]; simp
theorem paramB_frftSL (θ : ℝ) : paramB (frftSL θ) = Real.sin θ := by
  rw [paramB_apply, frftSL]; simp
theorem paramC_frftSL (θ : ℝ) : paramC (frftSL θ) = -Real.sin θ := by
  rw [paramC_apply, frftSL]; simp
theorem paramD_frftSL (θ : ℝ) : paramD (frftSL θ) = Real.cos θ := by
  rw [paramD_apply, frftSL]; simp

/-- Quarter-turn matrix in `SL(2, ℝ)` corresponding to the Fourier transform (`θ = π / 2`). -/
def fourierSL : Matrix.SpecialLinearGroup (Fin 2) ℝ := frftSL (Real.pi / 2)

theorem paramA_fourierSL : paramA fourierSL = 0 := by rw [fourierSL, paramA_frftSL]; simp
theorem paramB_fourierSL : paramB fourierSL = 1 := by rw [fourierSL, paramB_frftSL]; simp
theorem paramC_fourierSL : paramC fourierSL = -1 := by rw [fourierSL, paramC_frftSL]; simp
theorem paramD_fourierSL : paramD fourierSL = 0 := by rw [fourierSL, paramD_frftSL]; simp

/-- The upper-right entry of `fourierSL` is nonzero (`1 ≠ 0`). -/
theorem paramB_fourierSL_ne_zero : paramB fourierSL ≠ 0 := by rw [paramB_fourierSL]; norm_num

/-- At `fourierSL`, the pointwise LCT reduces to the rescaled Fourier transform. -/
theorem lctFun_fourierSL (f : ℝ → ℂ) (u : ℝ) :
    lctFun fourierSL f u = MeasureTheory.lctNormConst 1 * 𝓕 f (u / (2 * Real.pi)) := by
  rw [lctFun_eq_fourier paramB_fourierSL_ne_zero]
  simp only [paramA_fourierSL, paramB_fourierSL, paramD_fourierSL, zero_div, lctChirp_zero_left,
    mul_one, one_mul]

/-- The continuous Boehmian LCT at `fourierSL` agrees on embedded `L12` elements with `𝓕`. -/
theorem lctBoehmianCont_fourierSL_embed (f : L12) (u : ℝ) :
    lctBoehmianCont fourierSL paramB_fourierSL_ne_zero
        (embedL12 fourierSL paramB_fourierSL_ne_zero f) u =
      MeasureTheory.lctNormConst 1 * 𝓕 (f : ℝ → ℂ) (u / (2 * Real.pi)) := by
  rw [lctBoehmianCont_embed, lctFun_fourierSL]

/-- For `sin θ ≠ 0`, the LCT of `frftSL θ` is the fractional Fourier integral transform. -/
theorem lctFun_frftSL {θ : ℝ} (hsin : Real.sin θ ≠ 0) (f : ℝ → ℂ) (u : ℝ) :
    lctFun (frftSL θ) f u = MeasureTheory.lctNormConst (Real.sin θ) *
      ∫ t : ℝ, Complex.exp ((I / 2) * (((Real.cos θ / Real.sin θ : ℝ) : ℂ) * (t : ℂ) ^ 2 -
        (2 / (Real.sin θ : ℂ)) * (u : ℂ) * (t : ℂ) +
        ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * (u : ℂ) ^ 2)) * f t := by
  rw [lctFun_of_ne_zero (by rw [paramB_frftSL]; exact hsin)]
  simp only [paramA_frftSL, paramB_frftSL, paramD_frftSL]

/-- Density of $\mathcal{L}^{1,2}(\mathbb{R})$ in $L^2(\mathbb{R})$ (Definition 2.1, lines
88–90): every $g \in L^2(\mathbb{R})$ is the $L^2$-limit of a sequence
$f_n \in \mathcal{L}^{1,2}(\mathbb{R})$ with $\mathcal{L}_A(f_n) \to \mathcal{L}_A(g)$ in
$L^2(\mathbb{R})$. -/
theorem exists_l12_tendsto_lpTwo (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ∃ f : ℕ → L12, Tendsto (fun n ↦ (f n).toLpTwo) atTop (𝓝 g) ∧
      Tendsto (fun n ↦ MeasureTheory.lct1DLIE A (f n).toLpTwo) atTop
        (𝓝 (MeasureTheory.lct1DLIE A g)) := by
  have hdense :
      DenseRange (SchwartzMap.toLpCLM (𝕜 := ℂ) (E := ℝ) (F := ℂ) 2 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hseq : ∀ n : ℕ, ∃ φ : SchwartzMap ℝ ℂ,
      dist (φ.toLp 2 volume) g < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hdense g) (1 / ((n : ℝ) + 1))
      (by positivity)
    rw [dist_comm, SchwartzMap.toLpCLM_apply] at hdist
    exact ⟨φ, hdist⟩
  choose φ hφ using hseq
  refine ⟨fun n ↦ L12.ofSchwartz (φ n), ?_, plancherel_lct_tendsto A ?_⟩
  all_goals
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rw [L12.toLpTwo_ofSchwartz]
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    exact (hφ n).trans (hle.trans_lt hN)

/-! ### Boehmian algebra operations -/

/-- Complex scalar multiplication on quotient representatives in `BoehmianL12 A hb`. -/
theorem boehmianL12_smul_mk {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (c : ℂ) (p : BoehmianPair (L12With A hb) (deltaSeqSetWith A hb)) :
    c • Boehmian.mk p = Boehmian.mk
      ⟨fun n ↦ c • p.num n, p.den, p.den_mem, Boehmian.scalarPair_compat c p⟩ := by rfl

/-- Addition on quotient representatives in `BoehmianL12 A hb`. -/
theorem boehmianL12_add_mk {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (p q : BoehmianPair (L12With A hb) (deltaSeqSetWith A hb)) :
    Boehmian.mk p + Boehmian.mk q = Boehmian.mk
      ⟨fun n ↦ p.num n * q.den n + q.num n * p.den n, fun n ↦ p.den n * q.den n,
        IsDeltaFamily.mul_mem (G := L12With A hb) p.den_mem q.den_mem, fun m n ↦ by
          simpa only [smul_eq_mul, mul_comm (p.num _), mul_comm (q.num _)] using
            Boehmian.addPair_compat p q m n⟩ := by
  rw [Boehmian.mk_add_mk]; refine Boehmian.sound fun m n ↦ ?_
  simpa only [smul_eq_mul, mul_comm (p.num _), mul_comm (q.num _)] using
    Boehmian.addPair_compat p q m n

/-- Chirp convolution multiplication on quotient representatives in `BoehmianL12 A hb`. -/
theorem boehmianL12_mul_mk {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (p q : BoehmianPair (L12With A hb) (deltaSeqSetWith A hb)) :
    Boehmian.mk p * Boehmian.mk q = Boehmian.mk
      ⟨fun n ↦ p.num n * q.num n, fun n ↦ p.den n * q.den n,
        IsDeltaFamily.mul_mem (G := L12With A hb) p.den_mem q.den_mem,
        Boehmian.mulPair_compat p q⟩ := by rfl

/-! ### Consistency, linearity, and injectivity -/

private theorem lctBoehmianCont_tendsto {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) (p : BoehmianPair (L12With A hb) (deltaSeqSetWith A hb)) (u : ℝ) :
    Tendsto (fun n ↦ lctFun A (p.num n).toL12 u) atTop
      (𝓝 (lctBoehmianCont A hb (Boehmian.mk p) u)) :=
  (tendstoUniformlyOn_lctBoehmianCont hb p isCompact_singleton).tendsto_at (mem_singleton u)

private theorem lctBoehmianCont_mk_eq_of_tendsto {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) (r : BoehmianPair (L12With A hb) (deltaSeqSetWith A hb))
    {u : ℝ} {z : ℂ} (hz : Tendsto (fun n ↦ lctFun A (r.num n).toL12 u) atTop (𝓝 z)) :
    lctBoehmianCont A hb (Boehmian.mk r) u = z :=
  tendsto_nhds_unique (lctBoehmianCont_tendsto hb r u) hz

private theorem lctFun_smul_l12 {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    (c : ℂ) (f : L12) (u : ℝ) : lctFun A (c • f : L12) u = c * lctFun A f u := by
  rw [lctFun_congr_ae hb (L12.coeFn_smul c f) u, lctFun_smul, Pi.smul_apply, smul_eq_mul]

private theorem lctFun_mul_with {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    (f g : L12With A hb) (u : ℝ) :
    lctFun A (f * g).toL12 u = lctChi A u * lctFun A f.toL12 u * lctFun A g.toL12 u := by
  rw [L12With.toL12_mul, lctFun_congr_ae hb (L12.coeFn_lctConv A _ _) u,
    lctFun_lctConvFun hb f.toL12.integrable g.toL12.integrable u]

/-- Theorem 3.1 (lines 160–162): consistency of `lctBoehmian` and `lctBoehmianCont` with
`lct1DLIE` and `lctFun` on embedded `L12` functions. -/
theorem lctBoehmian_consistency (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0)
    (f : L12) :
    lctBoehmian A hb (embedL12 A hb f) = Boehmian.embed (MeasureTheory.lct1DLIE A f.toLpTwo) ∧
      ∀ u : ℝ, lctBoehmianCont A hb (embedL12 A hb f) u = lctFun A f u :=
  ⟨lctBoehmian_embed f, lctBoehmianCont_embed f⟩

/-- Almost-everywhere agreement between `lct1DLIE` and `lctBoehmianCont` on embedded `L12`. -/
theorem coeFn_lct1DLIE_eq_lctBoehmianCont_embed (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hb : paramB A ≠ 0) (f : L12) :
    (⇑(MeasureTheory.lct1DLIE A f.toLpTwo) : ℝ → ℂ) =ᵐ[volume]
      lctBoehmianCont A hb (embedL12 A hb f) :=
  (coeFn_lct1DLIE_of_l12 A f).trans (.of_forall fun u ↦ (lctBoehmianCont_embed f u).symm)

/-- Additivity of the continuous Boehmian LCT `lctBoehmianCont A hb`. -/
theorem lctBoehmianCont_add {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (F G : BoehmianL12 A hb) :
    lctBoehmianCont A hb (F + G) = lctBoehmianCont A hb F + lctBoehmianCont A hb G := by
  induction F, G using Boehmian.ind₂ with
  | h p q =>
  ext u
  rw [ContinuousMap.coe_add, Pi.add_apply, Boehmian.mk_add_mk]
  refine lctBoehmianCont_mk_eq_of_tendsto hb _ ?_
  rw [show (fun n ↦ lctFun A (q.den n • p.num n + p.den n • q.num n).toL12 u) = fun n ↦
      (lctChi A u * lctFun A (q.den n).toL12 u) * lctFun A (p.num n).toL12 u +
      (lctChi A u * lctFun A (p.den n).toL12 u) * lctFun A (q.num n).toL12 u from
    funext fun n ↦ by simp only [L12With.toL12_add, smul_eq_mul,
      lctFun_congr_ae hb (L12.coeFn_add _ _) u, lctFun_add (L12.integrable _) (L12.integrable _),
      Pi.add_apply, lctFun_mul_with hb]]
  simpa only [one_mul] using
    ((tendsto_lctChi_mul_lctFun_deltaSeq hb (mem_deltaSeqSetWith_iff.mp q.den_mem) u).mul
      (lctBoehmianCont_tendsto hb p u)).add
    ((tendsto_lctChi_mul_lctFun_deltaSeq hb (mem_deltaSeqSetWith_iff.mp p.den_mem) u).mul
      (lctBoehmianCont_tendsto hb q u))

/-- Complex homogeneity of the continuous Boehmian LCT `lctBoehmianCont A hb`. -/
theorem lctBoehmianCont_smul {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (c : ℂ) (F : BoehmianL12 A hb) :
    lctBoehmianCont A hb (c • F) = c • lctBoehmianCont A hb F := by
  induction F using Boehmian.ind with
  | h p =>
  ext u
  rw [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, Boehmian.scalar_smul_mk]
  refine lctBoehmianCont_mk_eq_of_tendsto hb _ ?_
  rw [show (fun n ↦ lctFun A (c • p.num n).toL12 u) = fun n ↦ c * lctFun A (p.num n).toL12 u
    from funext fun n ↦ by rw [L12With.toL12_smul, lctFun_smul_l12 hb]]
  exact tendsto_const_nhds.mul (lctBoehmianCont_tendsto hb p u)

/-- Theorem 3.3(a) (line 169): the continuous Boehmian LCT as a `ℂ`-linear map
`BoehmianL12 A hb →ₗ[ℂ] C(ℝ, ℂ)`. -/
def lctBoehmianContLinear (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0) :
    BoehmianL12 A hb →ₗ[ℂ] C(ℝ, ℂ) where
  toFun := lctBoehmianCont A hb; map_add' := lctBoehmianCont_add; map_smul' := lctBoehmianCont_smul

@[simp] theorem lctBoehmianContLinear_apply {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {hb : paramB A ≠ 0} (F : BoehmianL12 A hb) :
    lctBoehmianContLinear A hb F = lctBoehmianCont A hb F := by rfl

/-- Semigroup action compatibility for `lctBoehmianCont`. -/
theorem lctBoehmianCont_action {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (s : L12With A hb) (F : BoehmianL12 A hb) (u : ℝ) :
    lctBoehmianCont A hb (s • F) u =
      (lctChi A u * lctFun A s.toL12 u) * lctBoehmianCont A hb F u := by
  induction F using Boehmian.ind with
  | h p =>
  change lctBoehmianCont A hb (Boehmian.mk _) u = _
  refine lctBoehmianCont_mk_eq_of_tendsto hb _ ?_
  rw [show (fun n ↦ lctFun A (s • p.num n).toL12 u) =
      fun n ↦ (lctChi A u * lctFun A s.toL12 u) * lctFun A (p.num n).toL12 u
    from funext fun n ↦ by rw [smul_eq_mul, lctFun_mul_with hb, mul_assoc]]
  exact tendsto_const_nhds.mul (lctBoehmianCont_tendsto hb p u)

/-- Kernel characterization: `lctBoehmianCont A hb F = 0 ↔ F = 0`. -/
theorem lctBoehmianCont_eq_zero_iff {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {hb : paramB A ≠ 0} {F : BoehmianL12 A hb} :
    lctBoehmianCont A hb F = 0 ↔ F = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; exact (lctBoehmianContLinear A hb).map_zero⟩
  induction F using Boehmian.ind with
  | h p =>
    have hnum : ∀ k : ℕ, p.num k = 0 := fun k ↦ by
      have hlct : lctFun A (p.num k).toL12 = 0 := by
        ext u; have heq := lctChi_mul_lctFun_mul_lctBoehmianCont p k u
        rw [h, ContinuousMap.coe_zero, Pi.zero_apply, mul_zero] at heq; exact heq.symm
      have hlp : MeasureTheory.lct1DLIE A (p.num k).toL12.toLpTwo = 0 := Lp.ext (by
        filter_upwards [coeFn_lct1DLIE_of_l12 A (p.num k).toL12,
          Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with u h1 h2
        rw [h1, hlct, Pi.zero_apply, h2, Pi.zero_apply])
      rw [← map_zero (MeasureTheory.lct1DLIE A), ← L12.toLpTwoLinearMap_apply,
        ← map_zero L12.toLpTwoLinearMap] at hlp
      exact L12With.ext (L12.toLpTwoLinearMap_injective ((MeasureTheory.lct1DLIE A).injective hlp))
    rw [← Boehmian.mk_zero p.den p.den_mem]; exact Boehmian.sound fun m n ↦ by simp [hnum]

/-- Theorem 3.2 (injectivity part, lines 163–165):
injectivity of the continuous Boehmian LCT `lctBoehmianCont A hb`. -/
theorem lctBoehmianCont_injective (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hb : paramB A ≠ 0) : Function.Injective (lctBoehmianCont A hb) := fun F G hFG ↦ by
  rw [← sub_eq_zero, ← lctBoehmianCont_eq_zero_iff (A := A) (hb := hb),
    ← lctBoehmianContLinear_apply, map_sub, lctBoehmianContLinear_apply,
    lctBoehmianContLinear_apply, hFG, sub_self]

/-- Injectivity of `lctC0L2 A hb : L12 →ₗ[ℂ] C0L2`. -/
theorem lctC0L2_injective {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0) :
    Function.Injective (lctC0L2 A hb) := fun f g hfg ↦ by
  refine L12.toLpTwoLinearMap_injective ((MeasureTheory.lct1DLIE A).injective ?_)
  rw [L12.toLpTwoLinearMap_apply, L12.toLpTwoLinearMap_apply]; apply Lp.ext
  filter_upwards [coeFn_lct1DLIE_eq_lctC0L2 (hb := hb) f,
    coeFn_lct1DLIE_eq_lctC0L2 (hb := hb) g] with u hf hg
  rw [hf, hg, hfg]

/-! ### Generic tail-shifted and scalar-rescaled Boehmian lift -/

section TailScaled

private structure TailScaledLift (G₁ S₁ G₂ S₂ : Type)
    [CommSemigroup S₁] [AddCommGroup G₁] [SMul S₁ G₁] [Module ℂ G₁]
    [CommSemigroup S₂] [AddCommGroup G₂] [SMul S₂ G₂] [Module ℂ G₂] [SMul ℂ S₂]
    (Δ₁ : Set (ℕ → S₁)) (Δ₂ : Set (ℕ → S₂)) where
  mapG : G₁ →ₗ[ℂ] G₂
  mapS : S₁ → S₂
  mapS_mul : ∀ s t : S₁, mapS (s * t) = mapS s * mapS t
  compat : ∀ (s : S₁) (x : G₁), mapG (s • x) = mapS s • mapG x
  smul_assoc : ∀ (c : ℂ) (s : S₂) (x : G₂), (c • s) • x = c • (s • x)
  smul_mul_smul : ∀ (c d : ℂ) (s t : S₂), (c • s) * (d • t) = (c * d) • (s * t)
  shift : ∀ {φ : ℕ → S₁}, φ ∈ Δ₁ → ℕ
  scale : ∀ {φ : ℕ → S₁}, φ ∈ Δ₁ → ℕ → ℂ
  den_mem : ∀ {φ : ℕ → S₁} (hφ : φ ∈ Δ₁),
    (fun n ↦ scale hφ (n + shift hφ) • mapS (φ (n + shift hφ))) ∈ Δ₂

variable {G₁ S₁ G₂ S₂ : Type}
  [CommSemigroup S₁] [AddCommGroup G₁] [SMul S₁ G₁] [Module ℂ G₁]
  [CommSemigroup S₂] [AddCommGroup G₂] [SMul S₂ G₂] [Module ℂ G₂] [SMul ℂ S₂]
  {Δ₁ : Set (ℕ → S₁)} {Δ₂ : Set (ℕ → S₂)}

private noncomputable def tailScaledPair [SMulCommClass ℂ S₂ G₂]
    (L : TailScaledLift G₁ S₁ G₂ S₂ Δ₁ Δ₂) (p : BoehmianPair G₁ Δ₁) : BoehmianPair G₂ Δ₂ :=
  let N := L.shift p.den_mem; let c := L.scale p.den_mem
  { num := fun n ↦ c (n + N) • L.mapG (p.num (n + N))
    den := fun n ↦ c (n + N) • L.mapS (p.den (n + N))
    den_mem := L.den_mem p.den_mem
    compat := fun m n ↦ by
      rw [L.smul_assoc, L.smul_assoc, ← smul_comm (c (m + N)) (L.mapS (p.den (n + N))),
        ← smul_comm (c (n + N)) (L.mapS (p.den (m + N))), smul_smul, smul_smul,
        ← L.compat, ← L.compat, p.compat (m + N) (n + N), mul_comm (c (n + N))] }

private theorem tailScaledPair_equiv [SMulCommClass ℂ S₂ G₂]
    (L : TailScaledLift G₁ S₁ G₂ S₂ Δ₁ Δ₂) {p q : BoehmianPair G₁ Δ₁} (hpq : p.Equiv q) :
    (tailScaledPair L p).Equiv (tailScaledPair L q) := fun m n ↦ by
  let Np := L.shift p.den_mem; let Nq := L.shift q.den_mem; dsimp only [tailScaledPair]
  rw [L.smul_assoc, L.smul_assoc,
    ← smul_comm (L.scale p.den_mem (m + Np)) (L.mapS (q.den (n + Nq))),
    ← smul_comm (L.scale q.den_mem (n + Nq)) (L.mapS (p.den (m + Np))),
    smul_smul, smul_smul, ← L.compat, ← L.compat, hpq (m + Np) (n + Nq),
    mul_comm (L.scale q.den_mem (n + Nq))]

private theorem tailScaled_cross [IsSemigroupAction S₂ G₂]
    (L : TailScaledLift G₁ S₁ G₂ S₂ Δ₁ Δ₂) {b₁ b₂ c₁ c₂ : S₁} {x₁ x₂ : G₁}
    (h : b₁ • x₁ = b₂ • x₂) :
    (L.mapS b₁ * L.mapS c₁) • L.mapS c₂ • L.mapG x₁ =
      (L.mapS b₂ * L.mapS c₂) • L.mapS c₁ • L.mapG x₂ := by
  rw [mul_comm (L.mapS b₁), mul_smul_of_semigroup, smul_comm_of_semigroup (L.mapS b₁), ← L.compat,
    h, L.compat, smul_comm_of_semigroup (L.mapS c₁), smul_comm_of_semigroup (L.mapS c₁),
    ← mul_smul_of_semigroup, mul_comm (L.mapS c₂)]

private noncomputable def tailScaledMap [IsSemigroupAction S₁ G₁] [SMulCommClass ℂ S₁ G₁]
    [IsSemigroupAction S₂ G₂] [SMulCommClass ℂ S₂ G₂] [IsDeltaFamily G₁ Δ₁] [IsDeltaFamily G₂ Δ₂]
    (L : TailScaledLift G₁ S₁ G₂ S₂ Δ₁ Δ₂) : Boehmian G₁ Δ₁ →ₗ[ℂ] Boehmian G₂ Δ₂ where
  toFun := Quotient.lift (fun p ↦ Boehmian.mk (tailScaledPair L p))
    (fun _ _ h ↦ Boehmian.sound (tailScaledPair_equiv L h))
  map_add' F G := by
    induction F, G using Boehmian.ind₂ with
    | h p q =>
    change Boehmian.mk (tailScaledPair L _) =
      Boehmian.mk (tailScaledPair L p) + Boehmian.mk (tailScaledPair L q)
    rw [Boehmian.mk_add_mk]; refine Boehmian.sound fun m n ↦ ?_; dsimp only [tailScaledPair]
    let Np := L.shift p.den_mem; let Nq := L.shift q.den_mem
    let hr := IsDeltaFamily.mul_mem (G := G₁) p.den_mem q.den_mem; let Nr := L.shift hr
    let cp := L.scale p.den_mem (n + Np); let cq := L.scale q.den_mem (n + Nq)
    let cr := L.scale hr (m + Nr)
    rw [L.smul_mul_smul, L.mapS_mul, L.mapG.map_add, L.compat, L.compat, L.smul_assoc,
      L.smul_assoc, ← smul_comm cr (L.mapS _ * L.mapS _), smul_smul, smul_add_of_semigroup,
      smul_add, smul_add_of_semigroup, smul_add, L.smul_assoc cq, L.smul_assoc cp,
      ← smul_comm cp (L.mapS (q.den (n + Nq))), ← smul_comm cq (L.mapS (p.den (n + Np))),
      smul_smul, smul_smul, ← smul_comm (cq * cp) (L.mapS _ * L.mapS _),
      ← smul_comm (cp * cq) (L.mapS _ * L.mapS _), smul_smul, smul_smul]
    have h1 := tailScaled_cross L (p.compat (m + Nr) (n + Np))
      (c₁ := q.den (n + Nq)) (c₂ := q.den (m + Nr))
    have h2 := tailScaled_cross L (q.compat (m + Nr) (n + Nq))
      (c₁ := p.den (n + Np)) (c₂ := p.den (m + Nr))
    rw [mul_comm (L.mapS (q.den _)) (L.mapS (p.den _)),
      mul_comm (L.mapS (q.den _)) (L.mapS (p.den _))] at h2
    rw [h1, h2, show cp * cq * cr = cr * (cq * cp) by ring,
      show cr * (cp * cq) = cr * (cq * cp) by ring]
  map_smul' c F := by
    induction F using Boehmian.ind with
    | h p =>
    change Boehmian.mk (tailScaledPair L _) = c • Boehmian.mk (tailScaledPair L p)
    rw [Boehmian.scalar_smul_mk]; refine Boehmian.sound fun m n ↦ ?_
    dsimp only [tailScaledPair]; let N := L.shift p.den_mem
    rw [L.smul_assoc, L.smul_assoc, L.mapG.map_smul,
      ← smul_comm (L.scale p.den_mem (m + N)) (L.mapS (p.den (n + N))),
      ← smul_comm c (L.mapS (p.den (n + N))), ← smul_comm c (L.mapS (p.den (m + N))),
      ← smul_comm (L.scale p.den_mem (n + N)) (L.mapS (p.den (m + N))),
      smul_smul, smul_smul, smul_smul, smul_smul, ← L.compat, ← L.compat,
      p.compat (m + N) (n + N)]; congr 1; ring

end TailScaled

/-! ### Modulation theorem -/

/-- Pointwise complex modulation `(M_k f)(t) = exp(I * k * t) * f t`. -/
def expMulFun (k : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ := Complex.exp (I * (k : ℂ) * (t : ℂ)) * f t

@[simp] theorem expMulFun_apply (k : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    expMulFun k f t = Complex.exp (I * (k : ℂ) * (t : ℂ)) * f t := by rfl

private theorem continuous_expMulFactor (k : ℝ) :
    Continuous (fun t : ℝ ↦ Complex.exp (I * (k : ℂ) * (t : ℂ))) := by fun_prop

private theorem norm_expMulFactor (k t : ℝ) : ‖Complex.exp (I * (k : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show I * (k : ℂ) * (t : ℂ) = ((k * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Pointwise modulation law for `lctFun` when `paramB A ≠ 0`. -/
theorem lctFun_expMulFun {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    (k : ℝ) (f : ℝ → ℂ) (u : ℝ) :
    lctFun A (expMulFun k f) u = Complex.exp (I * (paramD A : ℂ) * (k : ℂ) *
        (2 * (u : ℂ) - (paramB A : ℂ) * (k : ℂ)) / 2) * lctFun A f (u - paramB A * k) := by
  rw [lctFun_of_ne_zero hb, lctFun_of_ne_zero hb, mul_left_comm (Complex.exp _)]; congr 1
  rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only [expMulFun]; rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2; have hb' : (paramB A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  push_cast; field_simp [hb']; ring

/-- Pointwise modulation commutes with chirp convolution $*^A$. -/
theorem expMulFun_lctConvFun (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (k : ℝ) (f g : ℝ → ℂ) :
    expMulFun k (lctConvFun A f g) = lctConvFun A (expMulFun k f) (expMulFun k g) := by
  ext t; simp only [expMulFun_apply, lctConvFun_apply, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun τ ↦ ?_); dsimp only
  rw [show Complex.exp (I * (k : ℂ) * (t : ℂ)) = Complex.exp (I * (k : ℂ) * (τ : ℂ)) *
    Complex.exp (I * (k : ℂ) * ((t - τ : ℝ) : ℂ)) by
    rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring

private noncomputable def l12LinearOfAE (F : L12 → ℝ → ℂ)
    (h1 : ∀ f, Integrable (F f) volume) (h2 : ∀ f, MemLp (F f) 2 volume)
    (hadd : ∀ f g, F (f + g) =ᵐ[volume] fun t ↦ F f t + F g t)
    (hsmul : ∀ (c : ℂ) f, F (c • f) =ᵐ[volume] fun t ↦ c * F f t) : L12 →ₗ[ℂ] L12 where
  toFun f := L12.ofFun (F f) (h1 f) (h2 f)
  map_add' f g := L12.ext_ae (by
    filter_upwards [L12.coeFn_ofFun (F (f + g)) (h1 _) (h2 _), L12.coeFn_add _ _,
      L12.coeFn_ofFun (F f) (h1 f) (h2 f), L12.coeFn_ofFun (F g) (h1 g) (h2 g), hadd f g]
      with t a b c d e; rw [a, e, b, Pi.add_apply, c, d])
  map_smul' c f := L12.ext_ae (by
    filter_upwards [L12.coeFn_ofFun (F (c • f)) (h1 _) (h2 _), L12.coeFn_smul c _,
      L12.coeFn_ofFun (F f) (h1 f) (h2 f), hsmul c f] with t a b d e
    rw [RingHom.id_apply, a, e, b, Pi.smul_apply, smul_eq_mul, d])

/-- Modulation operator `f ↦ exp(I * k * t) * f t` as a `ℂ`-linear map `L12 →ₗ[ℂ] L12`. -/
def L12.expMul (k : ℝ) : L12 →ₗ[ℂ] L12 :=
  l12LinearOfAE (fun f ↦ expMulFun k f)
    (fun f ↦ f.integrable.mono ((continuous_expMulFactor k).aestronglyMeasurable.mul
      f.integrable.aestronglyMeasurable) (.of_forall fun t ↦ by
        rw [expMulFun_apply, norm_mul, norm_expMulFactor, one_mul]))
    (fun f ↦ MemLp.mono' f.memLp_two.norm ((continuous_expMulFactor k).aestronglyMeasurable.mul
      f.memLp_two.aestronglyMeasurable) (.of_forall fun t ↦ by
        rw [expMulFun_apply, norm_mul, norm_expMulFactor, one_mul]))
    (fun f g ↦ (L12.coeFn_add f g).mono fun _ ht ↦ by simp [ht, mul_add])
    (fun c f ↦ (L12.coeFn_smul c f).mono fun _ ht ↦ by simp [ht]; ring)

theorem L12.coeFn_expMul (k : ℝ) (f : L12) :
    (L12.expMul k f : ℝ → ℂ) =ᵐ[volume] expMulFun k f := L12.coeFn_ofFun _ _ _

/-- `L12.expMul k` is multiplicative with respect to chirp convolution $*^A$. -/
theorem L12.expMul_lctConv (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (k : ℝ) (f g : L12) :
    L12.expMul k (L12.lctConv A f g) = L12.lctConv A (L12.expMul k f) (L12.expMul k g) := by
  apply L12.ext_ae
  filter_upwards [L12.coeFn_expMul k (L12.lctConv A f g), L12.coeFn_lctConv A f g,
    L12.coeFn_lctConv A (L12.expMul k f) (L12.expMul k g), EventuallyEq.of_eq
      (lctConvFun_congr_ae A (L12.coeFn_expMul k f).symm (L12.coeFn_expMul k g).symm)]
    with t h1 h2 h3 h4
  rw [h1, expMulFun_apply, h2, ← expMulFun_apply, congrFun (expMulFun_lctConvFun A k f g) t,
    h4, ← h3]

private theorem hasCompactContinuousRep_expMul (k : ℝ) {f : L12}
    (hf : HasCompactContinuousRep f) : HasCompactContinuousRep (L12.expMul k f) := by
  rcases hf.exists_cc with ⟨φ, hφ⟩
  exact hasCompactContinuousRep_iff.mpr
    ⟨⟨⟨_, (continuous_expMulFactor k).mul φ.continuous⟩, φ.hasCompactSupport.mul_left⟩,
      (L12.coeFn_expMul k f).trans (hφ.mono fun _ ht ↦ by simp [ht])⟩

private theorem hasCompactContinuousRep_smul (c : ℂ) {f : L12}
    (hf : HasCompactContinuousRep f) : HasCompactContinuousRep (c • f) := by
  rcases hf.exists_cc with ⟨φ, hφ⟩
  exact hasCompactContinuousRep_iff.mpr
    ⟨c • φ, (L12.coeFn_smul c f).trans (hφ.mono fun _ ht ↦ by simp [ht])⟩

/-- Normalization factor `∫ lctChirp (a / b) t * (exp(I * k * t) * δ n t)` for modulation. -/
def modNormFactor (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (k : ℝ) (δ : ℕ → L12)
    (n : ℕ) : ℂ :=
  ∫ t : ℝ, lctChirp (paramA A / paramB A) t * (Complex.exp (I * (k : ℂ) * (t : ℂ)) * δ n t)

/-- As `n → ∞`, `modNormFactor A k δ n` converges to `1` for every `δ ∈ ▽`. -/
theorem tendsto_modNormFactor {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (k : ℝ)
    {δ : ℕ → L12} (hδ : IsDeltaSeq A δ) : Tendsto (modNormFactor A k δ) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨M, hM_one, hM⟩ := hδ.exists_nonneg_l1_bound
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_one
  let η : ℝ := ε / (4 * (|k| + 1) * M); have hη : 0 < η := by positivity
  filter_upwards [Metric.tendsto_nhds.mp (hδ.tail_tendsto_zero η hη) (ε / 4) (by positivity)]
    with n hn
  let g : ℝ → ℂ := fun t ↦ (Complex.exp (I * (k : ℂ) * (t : ℂ)) - 1) *
    (lctChirp (paramA A / paramB A) t * δ n t)
  have htwo : ∀ t : ℝ, ‖Complex.exp (I * (k : ℂ) * (t : ℂ)) - 1‖ ≤ 2 := fun t ↦
    (norm_sub_le _ _).trans_eq (by rw [norm_expMulFactor, norm_one]; norm_num)
  have hsub : modNormFactor A k δ n - 1 = ∫ t : ℝ, g t := by
    have hp : Integrable (fun t : ℝ ↦ lctChirp (paramA A / paramB A) t *
        (Complex.exp (I * (k : ℂ) * (t : ℂ)) * δ n t)) volume :=
      (δ n).integrable.norm.mono' ((continuous_lctChirp _).aestronglyMeasurable.mul
        ((continuous_expMulFactor k).aestronglyMeasurable.mul
          (δ n).integrable.aestronglyMeasurable)) (.of_forall fun t ↦ by
            rw [norm_mul, norm_mul, norm_lctChirp, one_mul, norm_expMulFactor, one_mul])
    conv_lhs => rw [modNormFactor, (hδ.integral_chirp_eq_one n).symm]
    rw [← integral_sub hp (integrable_chirp_mul _ (δ n).integrable)]
    exact integral_congr_ae (.of_forall fun t ↦ by dsimp only [g]; ring)
  have hbnd : Integrable (fun t : ℝ ↦ ‖g t‖) volume := by
    have hc : Continuous (fun t : ℝ ↦ (Complex.exp (I * (k : ℂ) * (t : ℂ)) - 1) *
        lctChirp (paramA A / paramB A) t) :=
      ((continuous_expMulFactor k).sub continuous_const).mul (continuous_lctChirp _)
    refine ((δ n).integrable.norm.const_mul 2).mono'
      ((hc.aestronglyMeasurable.mul (δ n).integrable.aestronglyMeasurable).norm.congr
        (.of_forall fun t ↦ by dsimp only [g, Pi.mul_apply]; congr 1; ring)) (.of_forall fun t ↦ by
        dsimp only [g]; rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, norm_lctChirp,
          one_mul]; exact mul_le_mul_of_nonneg_right (htwo t) (norm_nonneg _))
  let S : Set ℝ := {t : ℝ | η < |t|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hSc : ∫ t in Sᶜ, ‖g t‖ ≤ ε / 4 := calc
    _ ≤ ∫ t in Sᶜ, (ε / (4 * M)) * ‖δ n t‖ := setIntegral_mono_on hbnd.integrableOn
        ((δ n).integrable.norm.const_mul _).integrableOn hS.compl fun t ht ↦ by
          dsimp only [g]; rw [norm_mul, norm_mul, norm_lctChirp, one_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have harg := Real.norm_exp_I_mul_ofReal_sub_one_le (x := k * t)
          rw [show Complex.exp (I * ((k * t : ℝ) : ℂ)) = Complex.exp (I * (k : ℂ) * (t : ℂ))
            by congr 1; push_cast; ring, Real.norm_eq_abs, abs_mul] at harg
          have hk1 : (0 : ℝ) < |k| + 1 := by positivity
          exact (harg.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left (not_lt.mp ht)
            (by positivity)))).trans_eq (by dsimp only [η]; field_simp [hk1.ne', hM_pos.ne'])
    _ ≤ ∫ t : ℝ, (ε / (4 * M)) * ‖δ n t‖ := setIntegral_le_integral
        ((δ n).integrable.norm.const_mul _) (.of_forall fun _ ↦ mul_nonneg (by positivity)
        (norm_nonneg _))
    _ ≤ (ε / (4 * M)) * M := by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hM n) (by positivity)
    _ = ε / 4 := by field_simp [hM_pos.ne']
  have hS_le : ∫ t in S, ‖g t‖ ≤ 2 * (ε / 4) := calc
    _ ≤ ∫ t in S, 2 * ‖δ n t‖ := setIntegral_mono_on hbnd.integrableOn
        ((δ n).integrable.norm.const_mul 2).integrableOn hS fun t _ ↦ by
          dsimp only [g]; rw [norm_mul, norm_mul, norm_lctChirp, one_mul]
          exact mul_le_mul_of_nonneg_right (htwo t) (norm_nonneg _)
    _ = 2 * ∫ t in S, ‖δ n t‖ := integral_const_mul _ _
    _ ≤ 2 * (ε / 4) := by
        rw [dist_zero_right, Real.norm_of_nonneg (setIntegral_nonneg hS fun _ _ ↦ norm_nonneg _)]
          at hn
        exact mul_le_mul_of_nonneg_left hn.le zero_le_two
  rw [dist_eq_norm, hsub]
  calc ‖∫ t : ℝ, g t‖ ≤ ∫ t : ℝ, ‖g t‖ := norm_integral_le_integral_norm _
    _ = (∫ t in Sᶜ, ‖g t‖) + (∫ t in S, ‖g t‖) := by rw [← integral_add_compl hS hbnd, add_comm]
    _ < ε := by linarith

private theorem exists_modNormFactor_lower {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (k : ℝ)
    {δ : ℕ → L12} (hδ : IsDeltaSeq A δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (1 / 2 : ℝ) ≤ ‖modNormFactor A k δ n‖ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (tendsto_modNormFactor k hδ)
    (1 / 2) (by norm_num))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdn := hN n hn; rw [dist_eq_norm] at hdn
  have htri := norm_sub_norm_le (1 : ℂ) (modNormFactor A k δ n)
  rw [norm_one, norm_sub_rev] at htri; linarith

/-- Tail cutoff index beyond which `‖modNormFactor A k δ n‖ ≥ 1 / 2`. -/
def modDeltaSeqShift (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (k : ℝ) {δ : ℕ → L12}
    (hδ : IsDeltaSeq A δ) : ℕ := Classical.choose (exists_modNormFactor_lower k hδ)

theorem modDeltaSeqShift_spec {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (k : ℝ) {δ : ℕ → L12}
    (hδ : IsDeltaSeq A δ) {n : ℕ} (hn : modDeltaSeqShift A k hδ ≤ n) :
    (1 / 2 : ℝ) ≤ ‖modNormFactor A k δ n‖ :=
  Classical.choose_spec (exists_modNormFactor_lower k hδ) n hn

/-- Normalized modulated delta sequence
`n ↦ (modNormFactor A k δ (n + N))⁻¹ • L12.expMul k (δ (n + N))`. -/
def modDeltaSeq (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (k : ℝ) {δ : ℕ → L12}
    (hδ : IsDeltaSeq A δ) (n : ℕ) : L12 :=
  (modNormFactor A k δ (n + modDeltaSeqShift A k hδ))⁻¹ •
    L12.expMul k (δ (n + modDeltaSeqShift A k hδ))

private theorem inv_modNormFactor_norm_le {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (k : ℝ)
    {δ : ℕ → L12} (hδ : IsDeltaSeq A δ) (n : ℕ) :
    ‖(modNormFactor A k δ (n + modDeltaSeqShift A k hδ))⁻¹‖ ≤ 2 := by
  have hge := modDeltaSeqShift_spec k hδ (Nat.le_add_left _ n); rw [norm_inv]
  have hge' : (2⁻¹ : ℝ) ≤ ‖modNormFactor A k δ (n + modDeltaSeqShift A k hδ)‖ := by
    norm_num at hge ⊢; exact hge
  exact (inv_anti₀ (by norm_num) hge').trans_eq (by norm_num)

private theorem norm_modDeltaSeq_ae {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (k : ℝ)
    {δ : ℕ → L12} (hδ : IsDeltaSeq A δ) (n : ℕ) :
    (fun t : ℝ ↦ ‖modDeltaSeq A k hδ n t‖) =ᵐ[volume]
      fun t : ℝ ↦ ‖(modNormFactor A k δ (n + modDeltaSeqShift A k hδ))⁻¹‖ *
        ‖δ (n + modDeltaSeqShift A k hδ) t‖ := by
  let m := n + modDeltaSeqShift A k hδ
  filter_upwards [L12.coeFn_smul (modNormFactor A k δ m)⁻¹ (L12.expMul k (δ m)),
    L12.coeFn_expMul k (δ m)] with t h1 h2
  change ‖(((modNormFactor A k δ m)⁻¹ • L12.expMul k (δ m) : L12) : ℝ → ℂ) t‖ = _
  rw [h1, Pi.smul_apply, smul_eq_mul, norm_mul, h2, expMulFun_apply, norm_mul,
    norm_expMulFactor, one_mul]

/-- `modDeltaSeq A k hδ` belongs to `deltaSeqSet A`. -/
theorem modDeltaSeq_mem_deltaSeqSet (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (k : ℝ)
    {δ : ℕ → L12} (hδ : IsDeltaSeq A δ) : modDeltaSeq A k hδ ∈ deltaSeqSet A := by
  rw [mem_deltaSeqSet_iff]
  refine ⟨fun n ↦ hasCompactContinuousRep_smul _ (hasCompactContinuousRep_expMul k
      (hδ.continuous_compact _)), fun n ↦ ?_, ?_, fun ε hε ↦ ?_⟩
  · let m := n + modDeltaSeqShift A k hδ
    have hne : modNormFactor A k δ m ≠ 0 := fun h0 ↦ by
      have hge := modDeltaSeqShift_spec k hδ (Nat.le_add_left _ n)
      rw [h0, norm_zero] at hge; norm_num at hge
    have hae : (fun t : ℝ ↦ lctChirp (paramA A / paramB A) t * modDeltaSeq A k hδ n t) =ᵐ[volume]
        fun t : ℝ ↦ (modNormFactor A k δ m)⁻¹ *
          (lctChirp (paramA A / paramB A) t * (Complex.exp (I * (k : ℂ) * (t : ℂ)) * δ m t)) := by
      filter_upwards [L12.coeFn_smul (modNormFactor A k δ m)⁻¹ (L12.expMul k (δ m)),
        L12.coeFn_expMul k (δ m)] with t h1 h2
      change lctChirp _ t * (((modNormFactor A k δ m)⁻¹ • L12.expMul k (δ m) : L12) : ℝ → ℂ) t = _
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, expMulFun_apply]; ring
    rw [integral_congr_ae hae, integral_const_mul, ← modNormFactor, inv_mul_cancel₀ hne]
  · obtain ⟨M, _, hM⟩ := hδ.exists_nonneg_l1_bound
    exact ⟨2 * M, fun n ↦ by
      rw [integral_congr_ae (norm_modDeltaSeq_ae k hδ n), integral_const_mul]
      exact mul_le_mul (inv_modNormFactor_norm_le k hδ n) (hM _)
        (integral_nonneg fun _ ↦ norm_nonneg _) zero_le_two⟩
  · let N := modDeltaSeqShift A k hδ
    have hS : MeasurableSet {t : ℝ | ε < |t|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero, Function.comp_apply] using
        ((hδ.tail_tendsto_zero ε hε).comp (tendsto_add_atTop_nat N)).const_mul 2)
      (fun _ ↦ setIntegral_nonneg hS fun _ _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [setIntegral_congr_ae hS ((norm_modDeltaSeq_ae k hδ n).mono fun _ ht _ ↦ ht),
      integral_const_mul]
    exact mul_le_mul_of_nonneg_right (inv_modNormFactor_norm_le k hδ n)
      (setIntegral_nonneg hS fun _ _ ↦ norm_nonneg _)

private noncomputable def l12WithLift {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (k : ℝ) (mapL12 : L12 →ₗ[ℂ] L12)
    (hc : ∀ f g : L12, mapL12 (L12.lctConv A f g) = L12.lctConv A (L12.expMul k f) (mapL12 g)) :
    TailScaledLift (L12With A hb) (L12With A hb) (L12With A hb) (L12With A hb)
      (deltaSeqSetWith A hb) (deltaSeqSetWith A hb) where
  mapG := { toFun := fun x ↦ ⟨mapL12 x.toL12⟩
            map_add' := fun x y ↦ L12With.ext (mapL12.map_add x.toL12 y.toL12)
            map_smul' := fun c x ↦ L12With.ext (mapL12.map_smul c x.toL12) }
  mapS f := L12With.ofL12 (L12.expMul k f.toL12)
  mapS_mul s t := L12With.ext (L12.expMul_lctConv A k s.toL12 t.toL12)
  compat s x := L12With.ext (hc s.toL12 x.toL12)
  smul_assoc c s x := L12With.ext (L12.lctConv_smul_left A c s.toL12 x.toL12)
  smul_mul_smul c d s t := L12With.ext (by
    change L12.lctConv A (c • s.toL12) (d • t.toL12) = (c * d) • L12.lctConv A s.toL12 t.toL12
    rw [L12.lctConv_smul_left, L12.lctConv_smul_right, smul_smul])
  shift hφ := modDeltaSeqShift A k (mem_deltaSeqSetWith_iff.mp hφ)
  scale {φ} _ n := (modNormFactor A k (fun j ↦ (φ j).toL12) n)⁻¹
  den_mem hφ := mem_deltaSeqSetWith_iff.mpr
    (mem_deltaSeqSet_iff.mp (modDeltaSeq_mem_deltaSeqSet A k (mem_deltaSeqSetWith_iff.mp hφ)))

/-- Modulation operator `F ↦ exp(I * k * t) * F` on `BoehmianL12 A hb`. -/
def lctMod (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0) (k : ℝ) :
    BoehmianL12 A hb →ₗ[ℂ] BoehmianL12 A hb :=
  tailScaledMap (l12WithLift k (L12.expMul k) (L12.expMul_lctConv A k))

/-- Modulation on embedded `L12` functions agrees with `L12.expMul`. -/
theorem lctMod_embed {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (k : ℝ) (f : L12) :
    lctMod A hb k (embedL12 A hb f) = embedL12 A hb (L12.expMul k f) := by
  obtain ⟨δ, hδ⟩ := IsDeltaFamily.nonempty (G := L12With A hb) (Δ := deltaSeqSetWith A hb)
  have hδ' : IsDeltaSeq A (fun j ↦ (δ j).toL12) := mem_deltaSeqSetWith_iff.mp hδ
  rw [embedL12_apply, Boehmian.embed_eq_mk (L12With.ofL12 f) hδ, embedL12_apply,
    Boehmian.embed_eq_mk (L12With.ofL12 (L12.expMul k f))
      (mem_deltaSeqSetWith_iff.mpr (mem_deltaSeqSet_iff.mp (modDeltaSeq_mem_deltaSeqSet A k hδ')))]
  refine Boehmian.sound fun m n ↦ L12With.ext ?_
  let N := modDeltaSeqShift A k hδ'
  change L12.lctConv A (modDeltaSeq A k hδ' n)
      ((modNormFactor A k _ (m + N))⁻¹ • L12.expMul k (L12.lctConv A (δ (m + N)).toL12 f)) =
    L12.lctConv A (modDeltaSeq A k hδ' m) (L12.lctConv A (modDeltaSeq A k hδ' n) (L12.expMul k f))
  rw [L12.expMul_lctConv, ← L12.lctConv_smul_left]
  change L12.lctConv A (modDeltaSeq A k hδ' n) (L12.lctConv A (modDeltaSeq A k hδ' m)
      (L12.expMul k f)) = _
  rw [← L12.lctConv_assoc, ← L12.lctConv_assoc, L12.lctConv_comm A (modDeltaSeq A k hδ' n)]

/-- Unimodular quadratic phase multiplier `exp(I * d * k * (2 * u - b * k) / 2)`. -/
def modRangePhase (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (k u : ℝ) : ℂ :=
  Complex.exp (I * (paramD A : ℂ) * (k : ℂ) * (2 * (u : ℂ) - (paramB A : ℂ) * (k : ℂ)) / 2)

@[simp] theorem modRangePhase_apply (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (k u : ℝ) :
    modRangePhase A k u = Complex.exp
      (I * (paramD A : ℂ) * (k : ℂ) * (2 * (u : ℂ) - (paramB A : ℂ) * (k : ℂ)) / 2) := by rfl

private theorem continuous_modRangePhase (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (k : ℝ) :
    Continuous (modRangePhase A k) := by
  rw [show modRangePhase A k = fun u : ℝ ↦ Complex.exp (I * (paramD A : ℂ) * (k : ℂ) *
      (2 * (u : ℂ) - (paramB A : ℂ) * (k : ℂ)) / 2) from rfl]; fun_prop

private theorem norm_modRangePhase (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (k u : ℝ) :
    ‖modRangePhase A k u‖ = 1 := by
  rw [modRangePhase_apply, show I * (paramD A : ℂ) * (k : ℂ) *
      (2 * (u : ℂ) - (paramB A : ℂ) * (k : ℂ)) / 2 =
      ((paramD A * k * (2 * u - paramB A * k) / 2 : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem lctChi_mul_modRangePhase {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) (k u : ℝ) :
    lctChi A u * modRangePhase A k u = lctChi A (u - paramB A * k) := by
  rw [lctChi_apply, lctChi_apply, modRangePhase_apply, mul_assoc, lctChirp_apply, lctChirp_apply,
    ← Complex.exp_add]
  congr 2; have hb' : (paramB A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  push_cast; field_simp [hb']; ring

private theorem lctFun_expMul_l12 {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) (k : ℝ) (f : L12) (u : ℝ) :
    lctFun A (L12.expMul k f) u = modRangePhase A k u * lctFun A f (u - paramB A * k) := by
  rw [lctFun_congr_ae hb (L12.coeFn_expMul k f) u, lctFun_expMulFun hb k f u, modRangePhase_apply]

/-- Range modulation operator `g ↦ modRangePhase A k * g(· - b k)` on `C0L2With A hb`. -/
def rangeModChirpC0L2 (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0) (k : ℝ) :
    C0L2With A hb →ₗ[ℂ] C0L2With A hb where
  toFun φ :=
    ⟨{ toZeroAtInfty :=
        { toFun := fun u ↦ modRangePhase A k u * φ (u - paramB A * k)
          continuous_toFun := (continuous_modRangePhase A k).mul
            (φ.toC0L2.toZeroAtInfty.continuous.comp (continuous_id.sub continuous_const))
          zero_at_infty' := by
            have he : (fun u : ℝ ↦ u - paramB A * k) = Homeomorph.addRight (-(paramB A * k)) :=
              funext fun u ↦ sub_eq_add_neg u _
            have hlim := Metric.tendsto_nhds.mp (φ.toC0L2.toZeroAtInfty.zero_at_infty'.comp
              (he ▸ (Homeomorph.addRight (-(paramB A * k))).isClosedEmbedding.tendsto_cocompact))
            rw [Metric.tendsto_nhds]; intro ε hε
            filter_upwards [hlim ε hε] with u hu; rw [dist_zero_right] at hu ⊢
            change ‖modRangePhase A k u * φ (u - paramB A * k)‖ < ε
            rwa [norm_mul, norm_modRangePhase, one_mul] }
       memLp_two := by
        have hmem := φ.toC0L2.memLp_two.comp_measurePreserving
          (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) (paramB A * k))
        exact MemLp.mono' hmem.norm ((continuous_modRangePhase A k).aestronglyMeasurable.mul
          hmem.aestronglyMeasurable) (.of_forall fun u ↦ by
            change ‖modRangePhase A k u * φ (u - paramB A * k)‖ ≤ _
            rw [norm_mul, norm_modRangePhase, one_mul]; rfl) }⟩
  map_add' φ ψ := C0L2With.ext (funext fun u ↦ by
    change modRangePhase A k u * (φ + ψ) (u - paramB A * k) = _
    rw [C0L2With.coe_add, Pi.add_apply, mul_add]; rfl)
  map_smul' c φ := C0L2With.ext (funext fun u ↦ by
    change modRangePhase A k u * (c • φ) (u - paramB A * k) =
      (RingHom.id ℂ c • fun x ↦ modRangePhase A k x * φ (x - paramB A * k)) u
    rw [C0L2With.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.smul_apply,
      smul_eq_mul]; ring)

@[simp] theorem rangeModChirpC0L2_apply {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {hb : paramB A ≠ 0} (k : ℝ) (φ : C0L2With A hb) (u : ℝ) :
    rangeModChirpC0L2 A hb k φ u = modRangePhase A k u * φ (u - paramB A * k) := by rfl

/-- `rangeModChirpC0L2` preserves the chirped product $\odot_A$. -/
theorem rangeModChirpC0L2_mul {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (k : ℝ) (φ ψ : C0L2With A hb) :
    rangeModChirpC0L2 A hb k (φ * ψ) =
      rangeModChirpC0L2 A hb k φ * rangeModChirpC0L2 A hb k ψ := by
  ext u; simp only [rangeModChirpC0L2_apply, C0L2With.coe_mul]
  rw [← lctChi_mul_modRangePhase hb k u]; ring

private theorem coeFn_c0l2_smul_lpTwo {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {hb : paramB A ≠ 0} (φ : C0L2With A hb) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ((φ • g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun u ↦ lctChi A u * φ u * g u :=
  coeFn_chirpMulLpTwo A φ.toC0L2.toZeroAtInfty g

private theorem memLp_two_mul_sub {m : ℝ → ℂ} (hm : Continuous m) {C : ℝ}
    (hbnd : ∀ u : ℝ, ‖m u‖ ≤ C) (a : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun u ↦ m u * g (u - a)) 2 volume := by
  have hg := (Lp.memLp g).comp_measurePreserving
    (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) a)
  exact MemLp.mono' (hg.norm.const_mul (max C 0)) (hm.aestronglyMeasurable.mul
    hg.aestronglyMeasurable) (.of_forall fun u ↦ (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right ((hbnd u).trans (le_max_left _ _)) (norm_nonneg _)))

private noncomputable def bddMulSubLpTwo (m : ℝ → ℂ) (hm : Continuous m)
    (C : ℝ) (hbnd : ∀ u : ℝ, ‖m u‖ ≤ C) (a : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun g := (memLp_two_mul_sub hm hbnd a g).toLp (fun u ↦ m u * g (u - a))
  map_add' g₁ g₂ := Lp.ext (by
    have hmp := MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) a
    filter_upwards [(memLp_two_mul_sub hm hbnd a (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_two_mul_sub hm hbnd a g₁).toLp fun u ↦ m u * g₁ (u - a))
        ((memLp_two_mul_sub hm hbnd a g₂).toLp fun u ↦ m u * g₂ (u - a)),
      (memLp_two_mul_sub hm hbnd a g₁).coeFn_toLp, (memLp_two_mul_sub hm hbnd a g₂).coeFn_toLp,
      hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add g₁ g₂)] with u h1 h2 h3 h4 h5
    dsimp only [Function.comp_apply] at h5
    rw [h1, h5, Pi.add_apply, mul_add, h2, Pi.add_apply, h3, h4])
  map_smul' c g := Lp.ext (by
    have hmp := MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) a
    filter_upwards [(memLp_two_mul_sub hm hbnd a (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_two_mul_sub hm hbnd a g).toLp fun u ↦ m u * g (u - a)),
      (memLp_two_mul_sub hm hbnd a g).coeFn_toLp,
      hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c g)] with u h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h4
    rw [RingHom.id_apply, h1, h4, Pi.smul_apply, smul_eq_mul, h2, Pi.smul_apply, smul_eq_mul, h3]
    ring)

private theorem coeFn_bddMulSubLpTwo (m : ℝ → ℂ) (hm : Continuous m) (C : ℝ)
    (hbnd : ∀ u : ℝ, ‖m u‖ ≤ C) (a : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (bddMulSubLpTwo m hm C hbnd a g : ℝ → ℂ) =ᵐ[volume] fun u ↦ m u * g (u - a) :=
  (memLp_two_mul_sub hm hbnd a g).coeFn_toLp

/-- Range modulation operator `g ↦ modRangePhase A k * g(· - b k)` on `Lp ℂ 2 volume`. -/
def rangeModChirp (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (_hb : paramB A ≠ 0) (k : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  bddMulSubLpTwo (modRangePhase A k) (continuous_modRangePhase A k) 1
    (fun u ↦ (norm_modRangePhase A k u).le) (paramB A * k)

theorem coeFn_rangeModChirp (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0)
    (k : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (rangeModChirp A hb k g : ℝ → ℂ) =ᵐ[volume]
      fun u ↦ modRangePhase A k u * g (u - paramB A * k) :=
  coeFn_bddMulSubLpTwo (modRangePhase A k) (continuous_modRangePhase A k) 1
    (fun u ↦ (norm_modRangePhase A k u).le) (paramB A * k) g

/-- `rangeModChirp` intertwines the chirped `C0L2With` action on `Lp ℂ 2 volume`. -/
theorem rangeModChirp_smul {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (k : ℝ) (φ : C0L2With A hb) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    rangeModChirp A hb k (φ • g) = rangeModChirpC0L2 A hb k φ • rangeModChirp A hb k g := by
  apply Lp.ext
  have hqmp := (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ)
    (paramB A * k)).quasiMeasurePreserving
  filter_upwards [coeFn_rangeModChirp A hb k (φ • g), hqmp.ae_eq_comp (coeFn_c0l2_smul_lpTwo φ g),
    coeFn_c0l2_smul_lpTwo (rangeModChirpC0L2 A hb k φ) (rangeModChirp A hb k g),
    coeFn_rangeModChirp A hb k g] with u h1 h2 h3 h4
  dsimp only [Function.comp_apply] at h2
  rw [h1, h2, h3, rangeModChirpC0L2_apply, h4, ← lctChi_mul_modRangePhase hb k u]; ring

private theorem chirpMul_smul_left {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (c : ℂ) (φ : C0L2With A hb) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (c • φ) • g = c • (φ • g) := Lp.ext (by
  filter_upwards [coeFn_c0l2_smul_lpTwo (c • φ) g, Lp.coeFn_smul c (φ • g),
    coeFn_c0l2_smul_lpTwo φ g] with u h1 h2 h3
  rw [h1, C0L2With.coe_smul, Pi.smul_apply, smul_eq_mul, h2, Pi.smul_apply, smul_eq_mul, h3]; ring)

private theorem rangeModChirpC0L2_lctC0L2 {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {hb : paramB A ≠ 0} (k : ℝ) (f : L12) :
    rangeModChirpC0L2 A hb k ⟨lctC0L2 A hb f⟩ = ⟨lctC0L2 A hb (L12.expMul k f)⟩ := by
  ext u; rw [rangeModChirpC0L2_apply]
  change modRangePhase A k u * lctC0L2 A hb f (u - paramB A * k) = lctC0L2 A hb (L12.expMul k f) u
  rw [lctC0L2_apply, lctC0L2_apply, lctFun_expMul_l12 hb]

private theorem rangeModChirp_lct1DLIE {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {hb : paramB A ≠ 0} (k : ℝ) (f : L12) :
    rangeModChirp A hb k (MeasureTheory.lct1DLIE A f.toLpTwo) =
      MeasureTheory.lct1DLIE A (L12.expMul k f).toLpTwo := by
  apply Lp.ext
  have hqmp := (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ)
    (paramB A * k)).quasiMeasurePreserving
  filter_upwards [coeFn_rangeModChirp A hb k (MeasureTheory.lct1DLIE A f.toLpTwo),
    hqmp.ae_eq_comp (coeFn_lct1DLIE_of_l12 A f),
    coeFn_lct1DLIE_of_l12 A (L12.expMul k f)] with u h1 h2 h3
  dsimp only [Function.comp_apply] at h2; rw [h1, h2, h3, lctFun_expMul_l12 hb]

private noncomputable def rangeModLift (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0)
    (k : ℝ) :
    TailScaledLift (Lp ℂ 2 (volume : Measure ℝ)) (C0L2With A hb)
      (Lp ℂ 2 (volume : Measure ℝ)) (C0L2With A hb)
      (deltaRangeSeqSet A hb) (deltaRangeSeqSet A hb) where
  mapG := rangeModChirp A hb k; mapS := rangeModChirpC0L2 A hb k
  mapS_mul := rangeModChirpC0L2_mul k; compat := rangeModChirp_smul k
  smul_assoc := chirpMul_smul_left
  smul_mul_smul c d s t := C0L2With.ext (funext fun u ↦ by
    simp only [C0L2With.coe_mul, C0L2With.coe_smul, Pi.smul_apply, smul_eq_mul]; ring)
  shift hφ := modDeltaSeqShift A k (mem_deltaSeqSet_iff.mp
    (Classical.choose_spec (mem_deltaRangeSeqSet_iff.mp hφ)).1)
  scale {φ} hφ n := (modNormFactor A k (Classical.choose (mem_deltaRangeSeqSet_iff.mp hφ)) n)⁻¹
  den_mem := fun {φ} hφ ↦ by
    let δ := Classical.choose (mem_deltaRangeSeqSet_iff.mp hφ)
    have hδ := mem_deltaSeqSet_iff.mp (Classical.choose_spec (mem_deltaRangeSeqSet_iff.mp hφ)).1
    refine mem_deltaRangeSeqSet_iff.mpr ⟨modDeltaSeq A k hδ, modDeltaSeq_mem_deltaSeqSet A k hδ,
      funext fun n ↦ ?_⟩
    rw [congrFun (Classical.choose_spec (mem_deltaRangeSeqSet_iff.mp hφ)).2 _,
      rangeModChirpC0L2_lctC0L2]
    apply C0L2With.ext; ext u; rw [C0L2With.coe_smul, Pi.smul_apply, smul_eq_mul]
    change _ = lctC0L2 A hb (modDeltaSeq A k hδ n) u
    rw [lctC0L2_apply, lctC0L2_apply, modDeltaSeq, lctFun_smul_l12 hb]

/-- Range modulation operator `BoehmianRange A hb →ₗ[ℂ] BoehmianRange A hb`. -/
def boehmianRangeMod (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0) (k : ℝ) :
    BoehmianRange A hb →ₗ[ℂ] BoehmianRange A hb :=
  tailScaledMap (rangeModLift A hb k)

/-- Intertwining between domain modulation `lctMod` and range modulation `boehmianRangeMod`. -/
theorem lctBoehmian_mod {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (k : ℝ) (F : BoehmianL12 A hb) :
    lctBoehmian A hb (lctMod A hb k F) = boehmianRangeMod A hb k (lctBoehmian A hb F) := by
  induction F using Boehmian.ind with
  | h p =>
  have hL : lctMod A hb k (Boehmian.mk p) =
      Boehmian.mk (tailScaledPair (l12WithLift k (L12.expMul k) (L12.expMul_lctConv A k)) p) :=
    rfl
  have hR : ∀ q, boehmianRangeMod A hb k (Boehmian.mk q) =
      Boehmian.mk (tailScaledPair (rangeModLift A hb k) q) := fun _ ↦ rfl
  rw [hL, lctBoehmian_mk, lctBoehmian_mk, hR]; refine Boehmian.sound fun m n ↦ ?_
  dsimp only [tailScaledPair, l12WithLift, rangeModLift, LinearMap.coe_mk, AddHom.coe_mk]
  have hnum : ∀ (c : ℂ) (x : L12), MeasureTheory.lct1DLIE A (c • L12.expMul k x).toLpTwo =
      c • rangeModChirp A hb k (MeasureTheory.lct1DLIE A x.toLpTwo) := fun c x ↦ by
    rw [← L12.toLpTwoLinearMap_apply, map_smul, L12.toLpTwoLinearMap_apply, map_smul,
      rangeModChirp_lct1DLIE]
  have hden : ∀ (c : ℂ) (x : L12With A hb),
      lctC0L2Mul A hb (c • L12With.ofL12 (L12.expMul k x.toL12)) =
        c • rangeModChirpC0L2 A hb k (lctC0L2Mul A hb x) := fun c x ↦ by
    apply C0L2With.ext; ext u
    rw [C0L2With.coe_smul, Pi.smul_apply, smul_eq_mul, rangeModChirpC0L2_apply,
      coe_lctC0L2Mul, coe_lctC0L2Mul, L12With.toL12_smul, L12With.toL12_ofL12,
      lctFun_smul_l12 hb, lctFun_expMul_l12 hb]
  have hc : ∀ i j : ℕ, (lctC0L2Mul A hb (p.den j)) •
      MeasureTheory.lct1DLIE A (p.num i).toL12.toLpTwo =
      MeasureTheory.lct1DLIE A (p.den j • p.num i).toL12.toLpTwo := fun i j ↦ by
    simpa only [lctDomainAddHom_apply] using (lctDomainAddHom_compat hb (p.den j) (p.num i)).symm
  simp only [L12With.toL12_smul]
  rw [hnum, hden, chirpMul_smul_left, chirpMul_smul_left,
    ← smul_comm _ (rangeModChirpC0L2 A hb k _), ← smul_comm _ (rangeModChirpC0L2 A hb k _),
    smul_smul, smul_smul, ← rangeModChirp_smul, ← rangeModChirp_smul, hc, hc, p.compat, mul_comm]

/-- Repaired Theorem 3.3(b) (modulation, line 170):
`lctBoehmianCont A hb (lctMod A hb k F) u = modRangePhase A k u * lctBoehmianCont A hb F (u - bk)`.
-/
theorem lctBoehmianCont_mod {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (k : ℝ) (F : BoehmianL12 A hb) (u : ℝ) :
    lctBoehmianCont A hb (lctMod A hb k F) u =
      Complex.exp (I * (paramD A : ℂ) * (k : ℂ) *
          (2 * (u : ℂ) - (paramB A : ℂ) * (k : ℂ)) / 2) *
        lctBoehmianCont A hb F (u - paramB A * k) := by
  induction F using Boehmian.ind with
  | h p =>
  let q := tailScaledPair (l12WithLift k (L12.expMul k) (L12.expMul_lctConv A k)) p
  change lctBoehmianCont A hb (Boehmian.mk q) u = _
  refine lctBoehmianCont_mk_eq_of_tendsto hb q ?_
  let δ : ℕ → L12 := fun j ↦ (p.den j).toL12
  have hδ := mem_deltaSeqSetWith_iff.mp p.den_mem; let N := modDeltaSeqShift A k hδ
  have hlim_c : Tendsto (fun n ↦ (modNormFactor A k δ (n + N))⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, inv_one] using
      ((tendsto_modNormFactor k hδ).comp (tendsto_add_atTop_nat N)).inv₀ one_ne_zero
  have hlim_p := (lctBoehmianCont_tendsto hb p (u - paramB A * k)).comp (tendsto_add_atTop_nat N)
  rw [show (fun n ↦ lctFun A (q.num n).toL12 u) = fun n ↦ (modNormFactor A k δ (n + N))⁻¹ *
      (modRangePhase A k u * lctFun A (p.num (n + N)).toL12 (u - paramB A * k)) from
    funext fun n ↦ by
      dsimp only [q, tailScaledPair, l12WithLift, LinearMap.coe_mk, AddHom.coe_mk]
      rw [L12With.toL12_smul, L12With.toL12_ofL12, lctFun_smul_l12 hb, lctFun_expMul_l12 hb],
    ← modRangePhase_apply]
  simpa only [one_mul, Function.comp_apply] using hlim_c.mul (tendsto_const_nhds.mul hlim_p)

/-! ### Shift theorem -/

/-- Pointwise translation `(shiftFun τ f) t = f (t + τ)`. -/
def shiftFun (τ : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ := f (t + τ)

@[simp] theorem shiftFun_apply (τ : ℝ) (f : ℝ → ℂ) (t : ℝ) : shiftFun τ f t = f (t + τ) := by rfl

/-- Exact LCT shift formula for functions on `ℝ` when `paramB A ≠ 0`. -/
theorem lctFun_shiftFun {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    (τ : ℝ) (f : ℝ → ℂ) (u : ℝ) :
    lctFun A (shiftFun τ f) u = Complex.exp (I * (2 * (u : ℂ) + (paramA A : ℂ) * (τ : ℂ)) *
        ((τ : ℂ) / (2 * (paramB A : ℂ)))) *
      lctFun A (expMulFun (-(paramA A * τ / paramB A)) f) u := by
  rw [lctFun_of_ne_zero hb, lctFun_of_ne_zero hb, mul_left_comm (Complex.exp _)]; congr 1
  let g : ℝ → ℂ := fun x ↦ Complex.exp ((I / 2) * (((paramA A / paramB A : ℝ) : ℂ) *
      ((x - τ : ℝ) : ℂ) ^ 2 - (2 / (paramB A : ℂ)) * (u : ℂ) * ((x - τ : ℝ) : ℂ) +
      ((paramD A / paramB A : ℝ) : ℂ) * (u : ℂ) ^ 2)) * f x
  rw [show (fun t : ℝ ↦ _ * shiftFun τ f t) = fun t ↦ g (t + τ) from
      funext fun t ↦ by dsimp only [g, shiftFun]; rw [add_sub_cancel_right],
    integral_add_right_eq_self, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only [g, expMulFun]; rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2; have hb' : (paramB A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  push_cast; field_simp [hb']; ring

/-- Translation intertwines chirp convolution $*^A$ via modulation on the first factor. -/
theorem shiftFun_lctConvFun (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (τ : ℝ) (f g : ℝ → ℂ) :
    shiftFun τ (lctConvFun A f g) =
      lctConvFun A (expMulFun (-(paramA A * τ / paramB A)) f) (shiftFun τ g) := by
  ext t; simp only [shiftFun_apply, lctConvFun_apply, expMulFun_apply]
  refine integral_congr_ae (.of_forall fun s ↦ ?_); dsimp only
  have hwt : lctWeight A (t + τ) s =
      Complex.exp (I * ((-(paramA A * τ / paramB A) : ℝ) : ℂ) * (s : ℂ)) * lctWeight A t s := by
    simp only [lctWeight_apply, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hwt, show t + τ - s = t - s + τ by ring]; ring

/-- Symmetric translation-convolution identity on the second factor. -/
theorem shiftFun_lctConvFun_comm (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (τ : ℝ) (f g : ℝ → ℂ) :
    shiftFun τ (lctConvFun A f g) =
      lctConvFun A (shiftFun τ f) (expMulFun (-(paramA A * τ / paramB A)) g) := by
  rw [lctConvFun_comm, shiftFun_lctConvFun, lctConvFun_comm]

/-- Translation operator `f ↦ f(· + τ)` as a `ℂ`-linear map `L12 →ₗ[ℂ] L12`. -/
def L12.shift (τ : ℝ) : L12 →ₗ[ℂ] L12 :=
  l12LinearOfAE (fun f ↦ shiftFun τ f)
    (fun f ↦ (MeasureTheory.measurePreserving_add_right volume τ).integrable_comp_of_integrable
      f.integrable)
    (fun f ↦ f.memLp_two.comp_measurePreserving
      (MeasureTheory.measurePreserving_add_right volume τ))
    (fun f g ↦ ((MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) τ
      ).quasiMeasurePreserving.ae_eq_comp (L12.coeFn_add f g)).mono fun _ ht ↦ ht)
    (fun c f ↦ ((MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) τ
      ).quasiMeasurePreserving.ae_eq_comp (L12.coeFn_smul c f)).mono fun _ ht ↦ ht)

theorem L12.coeFn_shift (τ : ℝ) (f : L12) :
    (L12.shift τ f : ℝ → ℂ) =ᵐ[volume] shiftFun τ f := L12.coeFn_ofFun _ _ _

/-- Translation intertwines chirp convolution $*^A$ on `L12` via `L12.expMul`. -/
theorem L12.shift_lctConv (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (τ : ℝ) (f g : L12) :
    L12.shift τ (L12.lctConv A f g) =
      L12.lctConv A (L12.expMul (-(paramA A * τ / paramB A)) f) (L12.shift τ g) := by
  apply L12.ext_ae
  have hqmp := (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ)
    τ).quasiMeasurePreserving
  filter_upwards [L12.coeFn_shift τ (L12.lctConv A f g), hqmp.ae_eq_comp (L12.coeFn_lctConv A f g),
    L12.coeFn_lctConv A (L12.expMul (-(paramA A * τ / paramB A)) f) (L12.shift τ g),
    EventuallyEq.of_eq (lctConvFun_congr_ae A (L12.coeFn_expMul _ f).symm
      (L12.coeFn_shift τ g).symm)] with t h1 h2 h3 h4
  dsimp only [Function.comp_apply] at h2
  rw [h1, shiftFun_apply, h2, ← shiftFun_apply τ (lctConvFun A f g) t,
    congrFun (shiftFun_lctConvFun A τ f g) t, h4, ← h3]

/-- Shift operator `F ↦ F(· + τ)` on `BoehmianL12 A hb`. -/
def lctShift (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0) (τ : ℝ) :
    BoehmianL12 A hb →ₗ[ℂ] BoehmianL12 A hb :=
  tailScaledMap (l12WithLift (-(paramA A * τ / paramB A)) (L12.shift τ) (L12.shift_lctConv A τ))

private noncomputable def lpTwoMulBCF (m : ℝ →ᵇ ℂ) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  bddMulSubLpTwo m m.continuous ‖m‖ (fun u ↦ m.norm_coe_le_norm u) 0

private theorem coeFn_lpTwoMulBCF (m : ℝ →ᵇ ℂ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (lpTwoMulBCF m g : ℝ → ℂ) =ᵐ[volume] fun u ↦ m u * g u := by
  filter_upwards [coeFn_bddMulSubLpTwo m m.continuous ‖m‖
    (fun u ↦ m.norm_coe_le_norm u) 0 g] with u hu
  dsimp only [lpTwoMulBCF]
  simpa only [sub_zero] using hu

private theorem lpTwoMulBCF_smul {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (m : ℝ →ᵇ ℂ) (s : C0L2With A hb) (x : Lp ℂ 2 (volume : Measure ℝ)) :
    lpTwoMulBCF m (s • x) = s • lpTwoMulBCF m x := Lp.ext (by
  filter_upwards [coeFn_lpTwoMulBCF m (s • x), coeFn_c0l2_smul_lpTwo s x,
    coeFn_c0l2_smul_lpTwo s (lpTwoMulBCF m x), coeFn_lpTwoMulBCF m x] with u h1 h2 h3 h4
  rw [h1, h2, h3, h4]; ring)

/-- Pointwise multiplier operator on `BoehmianRange A hb` induced by `m : ℝ →ᵇ ℂ`. -/
def boehmianRangeChirpMul (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0)
    (m : ℝ →ᵇ ℂ) : BoehmianRange A hb →ₗ[ℂ] BoehmianRange A hb where
  toFun := Boehmian.map (lpTwoMulBCF m).toAddMonoidHom (MulHom.id (C0L2With A hb))
    (fun s x ↦ by simpa only [LinearMap.toAddMonoidHom_coe, MulHom.id_apply] using
      lpTwoMulBCF_smul m s x) (fun hφ ↦ hφ)
  map_add' := (Boehmian.map (lpTwoMulBCF m).toAddMonoidHom (MulHom.id (C0L2With A hb))
    (fun s x ↦ by simpa only [LinearMap.toAddMonoidHom_coe, MulHom.id_apply] using
      lpTwoMulBCF_smul m s x) (fun hφ ↦ hφ)).map_add
  map_smul' c x :=
    Boehmian.map_smul (lpTwoMulBCF m).toAddMonoidHom (fun r y ↦ (lpTwoMulBCF m).map_smul r y)
      (MulHom.id (C0L2With A hb)) _ (fun hφ ↦ hφ) c x

/-- Bounded continuous chirp multiplier `exp(I * (2u + aτ) * τ / (2b))` from translation. -/
def shiftRangeChirpBCF (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (τ : ℝ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun u ↦ Complex.exp (I * (2 * (u : ℂ) + (paramA A : ℂ) * (τ : ℂ)) *
        ((τ : ℂ) / (2 * (paramB A : ℂ)))), by fun_prop⟩
    2 fun x y ↦ by
      dsimp only [ContinuousMap.coe_mk]
      have hn : ∀ z : ℝ, ‖Complex.exp (I * (2 * (z : ℂ) + (paramA A : ℂ) * (τ : ℂ)) *
          ((τ : ℂ) / (2 * (paramB A : ℂ))))‖ = 1 := fun z ↦ by
        rw [show I * (2 * (z : ℂ) + (paramA A : ℂ) * (τ : ℂ)) *
            ((τ : ℂ) / (2 * (paramB A : ℂ))) =
            (((2 * z + paramA A * τ) * (τ / (2 * paramB A)) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      exact (dist_le_norm_add_norm _ _).trans_eq (by rw [hn x, hn y]; norm_num)

/-- Range shift chirp multiplier operator on `BoehmianRange A hb`. -/
def boehmianRangeShiftChirp (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0)
    (τ : ℝ) : BoehmianRange A hb →ₗ[ℂ] BoehmianRange A hb :=
  boehmianRangeChirpMul A hb (shiftRangeChirpBCF A τ)

private theorem lctFun_shift_l12 {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    (τ : ℝ) (f : L12) (u : ℝ) :
    lctFun A (L12.shift τ f) u = shiftRangeChirpBCF A τ u *
      lctFun A (L12.expMul (-(paramA A * τ / paramB A)) f) u := by
  rw [lctFun_congr_ae hb (L12.coeFn_shift τ f) u, lctFun_shiftFun hb τ f u,
    ← lctFun_congr_ae hb (L12.coeFn_expMul _ f) u]; rfl

/-- Intertwining between `lctShift`, `lctMod`, and `boehmianRangeShiftChirp`. -/
theorem lctBoehmian_shift {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (τ : ℝ) (F : BoehmianL12 A hb) :
    lctBoehmian A hb (lctShift A hb τ F) =
      boehmianRangeShiftChirp A hb τ
        (lctBoehmian A hb (lctMod A hb (-(paramA A * τ / paramB A)) F)) := by
  induction F using Boehmian.ind with
  | h p =>
  let k := -(paramA A * τ / paramB A)
  let q := tailScaledPair (l12WithLift k (L12.expMul k) (L12.expMul_lctConv A k)) p
  change lctBoehmian A hb (Boehmian.mk (tailScaledPair _ p)) =
    boehmianRangeChirpMul A hb (shiftRangeChirpBCF A τ) (lctBoehmian A hb (Boehmian.mk q))
  rw [lctBoehmian_mk, lctBoehmian_mk]
  dsimp only [boehmianRangeChirpMul, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Boehmian.map_mk]; refine Boehmian.sound fun m n ↦ ?_
  dsimp only [q, tailScaledPair, l12WithLift, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.toAddMonoidHom_coe, MulHom.id_apply]
  have hnum : ∀ (c : ℂ) (x : L12), MeasureTheory.lct1DLIE A (c • L12.shift τ x).toLpTwo =
      lpTwoMulBCF (shiftRangeChirpBCF A τ) (MeasureTheory.lct1DLIE A
        (c • L12.expMul k x).toLpTwo) := fun c x ↦ Lp.ext (by
    filter_upwards [coeFn_lct1DLIE_of_l12 A _, coeFn_lpTwoMulBCF (shiftRangeChirpBCF A τ) _,
      coeFn_lct1DLIE_of_l12 A _] with u h1 h2 h3
    rw [h1, h2, h3, lctFun_smul_l12 hb, lctFun_smul_l12 hb, lctFun_shift_l12 hb]; ring)
  simp only [L12With.toL12_smul]
  rw [hnum, ← lpTwoMulBCF_smul, ← lpTwoMulBCF_smul]
  refine congrArg (lpTwoMulBCF (shiftRangeChirpBCF A τ)) ?_
  have hc := congrArg (lctDomainAddHom A hb) (q.compat m n)
  rw [lctDomainAddHom_compat, lctDomainAddHom_compat, lctDomainAddHom_apply,
    lctDomainAddHom_apply] at hc
  dsimp only [q, tailScaledPair, l12WithLift, LinearMap.coe_mk, AddHom.coe_mk, k] at hc ⊢
  simpa only [L12With.toL12_smul, L12With.toL12_ofL12] using hc

/-- Theorem 3.3(c) (shift, line 171): exact shift formula for `lctBoehmianCont`. -/
theorem lctBoehmianCont_shift {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (τ : ℝ) (F : BoehmianL12 A hb) (u : ℝ) :
    lctBoehmianCont A hb (lctShift A hb τ F) u =
      Complex.exp (I * (2 * (u : ℂ) + (paramA A : ℂ) * (τ : ℂ)) *
          ((τ : ℂ) / (2 * (paramB A : ℂ)))) *
        lctBoehmianCont A hb (lctMod A hb (-(paramA A * τ / paramB A)) F) u := by
  induction F using Boehmian.ind with
  | h p =>
  let k := -(paramA A * τ / paramB A)
  let ps := tailScaledPair (l12WithLift k (L12.shift τ) (L12.shift_lctConv A τ)) p
  let pm := tailScaledPair (l12WithLift k (L12.expMul k) (L12.expMul_lctConv A k)) p
  change lctBoehmianCont A hb (Boehmian.mk ps) u = _ * lctBoehmianCont A hb (Boehmian.mk pm) u
  refine lctBoehmianCont_mk_eq_of_tendsto hb ps ?_
  rw [show (fun n ↦ lctFun A (ps.num n).toL12 u) =
      fun n ↦ shiftRangeChirpBCF A τ u * lctFun A (pm.num n).toL12 u from funext fun n ↦ by
    dsimp only [ps, pm, tailScaledPair, l12WithLift, LinearMap.coe_mk, AddHom.coe_mk]
    rw [L12With.toL12_smul, L12With.toL12_ofL12, L12With.toL12_smul, L12With.toL12_ofL12,
      lctFun_smul_l12 hb, lctFun_smul_l12 hb, lctFun_shift_l12 hb]; ring]
  exact tendsto_const_nhds.mul (lctBoehmianCont_tendsto hb pm u)

/-! ### Repaired convolution theorem -/

private theorem eq_of_continuous_ae_eq {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hae : f =ᵐ[volume] g) : f = g := by
  by_contra hne
  have hopen : IsOpen {x : ℝ | f x ≠ g x} := by
    rw [show {x : ℝ | f x ≠ g x} = ((fun x ↦ f x - g x) ⁻¹' {0})ᶜ by ext x; simp [sub_eq_zero]]
    exact (isClosed_singleton.preimage (hf.sub hg)).isOpen_compl
  have hpos : 0 < volume {x : ℝ | f x ≠ g x} := hopen.measure_pos volume (Function.ne_iff.mp hne)
  rw [ae_iff.mp hae] at hpos; exact lt_irrefl 0 hpos

instance instIsDeltaFamilyC0L2With (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hb : paramB A ≠ 0) :
    IsDeltaFamily (C0L2With A hb) (deltaRangeSeqSet A hb) where
  nonempty := ⟨fun n ↦ ⟨lctC0L2 A hb (smoothDeltaSeq A n)⟩,
    mem_deltaRangeSeqSet_iff.mpr ⟨smoothDeltaSeq A, smoothDeltaSeq_mem_deltaSeqSet A, rfl⟩⟩
  mul_mem hφ hψ := deltaRangeSeqSet_mul_mem hφ hψ
  cancel := fun {ψ} hψ {φ₁ φ₂} h ↦ by
    have hlp : φ₁.toC0L2.toLpTwo = φ₂.toC0L2.toLpTwo := by
      refine deltaRangeSeqSet_cancel hψ fun m ↦ Lp.ext ?_
      have hm := congrArg (fun x : C0L2With A hb ↦ x.toC0L2.toLpTwo) (h m)
      have hae : ∀ φ : C0L2With A hb,
          ((ψ m • φ.toC0L2.toLpTwo : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
            ((ψ m • φ : C0L2With A hb).toC0L2.toLpTwo : ℝ → ℂ) := fun φ ↦ by
        filter_upwards [coeFn_c0l2_smul_lpTwo (ψ m) φ.toC0L2.toLpTwo, φ.toC0L2.coeFn_toLpTwo,
          (ψ m • φ : C0L2With A hb).toC0L2.coeFn_toLpTwo] with u h1 h2 h3
        rw [h1, h2, h3, smul_eq_mul]; exact (C0L2With.coe_mul (ψ m) φ u).symm
      filter_upwards [hae φ₁, hae φ₂] with u h1 h2; rw [h1, hm, ← h2]
    exact C0L2With.ext (eq_of_continuous_ae_eq φ₁.toC0L2.toZeroAtInfty.continuous
      φ₂.toC0L2.toZeroAtInfty.continuous
      (φ₁.toC0L2.coeFn_toLpTwo.symm.trans ((Lp.ext_iff.mp hlp).trans φ₂.toC0L2.coeFn_toLpTwo)))

/-- Non-unital commutative Boehmian ring $\mathcal{B}(C_0 \cap L^2, \bigtriangledown_0, \odot_A)$.
-/
abbrev BoehmianC0L2Range (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0) : Type :=
  HarmonicAnalysis.Boehmian (C0L2With A hb) (deltaRangeSeqSet A hb)

/-- Non-unital ring homomorphism `BoehmianL12 A hb →ₙ+* BoehmianC0L2Range A hb`. -/
def lctBoehmianC0L2 (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0) :
    BoehmianL12 A hb →ₙ+* BoehmianC0L2Range A hb where
  toAddMonoidHom :=
    Boehmian.map
      { toFun := lctC0L2Mul A hb
        map_zero' := C0L2With.ext (funext fun u ↦ by
          rw [coe_lctC0L2Mul, L12With.toL12_zero, lctFun_congr_ae hb L12.coeFn_zero u,
            lctFun_zero, Pi.zero_apply, C0L2With.coe_zero, Pi.zero_apply])
        map_add' := fun f g ↦ C0L2With.ext (funext fun u ↦ by
          rw [coe_lctC0L2Mul, C0L2With.coe_add, Pi.add_apply, coe_lctC0L2Mul, coe_lctC0L2Mul,
            L12With.toL12_add, lctFun_congr_ae hb (L12.coeFn_add f.toL12 g.toL12) u,
            lctFun_add f.toL12.integrable g.toL12.integrable, Pi.add_apply]) }
      (lctC0L2Mul A hb) (fun s x ↦ (lctC0L2Mul A hb).map_mul s x) (lctDomainAddHom_delta hb)
  map_mul' F G := by
    induction F, G using Boehmian.ind₂ with
    | h p q =>
    change Boehmian.map _ _ _ _ (Boehmian.mk p * Boehmian.mk q) =
      Boehmian.map _ _ _ _ (Boehmian.mk p) * Boehmian.map _ _ _ _ (Boehmian.mk q)
    rw [Boehmian.mk_mul_mk, Boehmian.map_mk, Boehmian.map_mk, Boehmian.map_mk, Boehmian.mk_mul_mk]
    refine Boehmian.sound fun m n ↦ ?_
    have hp := congrArg (lctC0L2Mul A hb) (p.compat m n)
    have hq := congrArg (lctC0L2Mul A hb) (q.compat m n)
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_eq_mul, map_mul] at hp hq ⊢
    rw [mul_mul_mul_comm, hp, hq, mul_mul_mul_comm]

/-- Repaired Theorem 3.4 (convolution theorem, lines 175–177):
`lctBoehmianCont A hb (F * G) u = lctChi A u * lctBoehmianCont A hb F u * lctBoehmianCont A hb G u`.
-/
theorem lctBoehmianCont_mul {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (F G : BoehmianL12 A hb) (u : ℝ) :
    lctBoehmianCont A hb (F * G) u =
      lctChi A u * lctBoehmianCont A hb F u * lctBoehmianCont A hb G u := by
  induction F, G using Boehmian.ind₂ with
  | h p q =>
  change lctBoehmianCont A hb (Boehmian.mk _) u = _
  refine lctBoehmianCont_mk_eq_of_tendsto hb _ ?_
  rw [show (fun n ↦ lctFun A (p.num n * q.num n).toL12 u) = fun n ↦
      lctChi A u * lctFun A (p.num n).toL12 u * lctFun A (q.num n).toL12 u from
    funext fun n ↦ lctFun_mul_with hb (p.num n) (q.num n) u]
  exact (tendsto_const_nhds.mul (lctBoehmianCont_tendsto hb p u)).mul
    (lctBoehmianCont_tendsto hb q u)

/-! ### Continuity theorems -/

private theorem continuous_lctDomainAddHom {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) : Continuous (lctDomainAddHom A hb) :=
  Isometry.continuous (Isometry.of_dist_eq fun f g ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, lctDomainAddHom_apply,
      MeasureTheory.norm_lct1DLIE, L12With.norm_eq (f - g), L12With.toL12_sub,
      L12.norm_eq_norm_toLpTwo])

/-- `lctBoehmian A hb` preserves `δ`-convergence. -/
theorem lctBoehmian_isDeltaConvergent {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) {F : ℕ → BoehmianL12 A hb} {L : BoehmianL12 A hb}
    (hconv : Boehmian.IsDeltaConvergent F L) :
    Boehmian.IsDeltaConvergent (fun n ↦ lctBoehmian A hb (F n)) (lctBoehmian A hb L) := by
  simp_rw [lctBoehmian_apply]
  exact Boehmian.map_isDeltaConvergent (lctDomainAddHom A hb) (continuous_lctDomainAddHom hb)
    (lctC0L2Mul A hb) (lctDomainAddHom_compat hb) (lctDomainAddHom_delta hb) hconv

/-- `lctBoehmian A hb` preserves `Δ`-convergence. -/
theorem lctBoehmian_isCapDeltaConvergent {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) {F : ℕ → BoehmianL12 A hb} {L : BoehmianL12 A hb}
    (hconv : Boehmian.IsCapDeltaConvergent F L) :
    Boehmian.IsCapDeltaConvergent (fun n ↦ lctBoehmian A hb (F n)) (lctBoehmian A hb L) := by
  simp_rw [lctBoehmian_apply]
  exact Boehmian.map_isCapDeltaConvergent (lctDomainAddHom A hb) (continuous_lctDomainAddHom hb)
    (lctC0L2Mul A hb) (lctDomainAddHom_compat hb) (lctDomainAddHom_delta hb) hconv

/-- $L^1$-$\delta$-convergence in $\mathcal{B}_{\mathcal{L}^{1,2}}$. -/
def IsL1DeltaConvergent (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0)
    (F : ℕ → BoehmianL12 A hb) (L : BoehmianL12 A hb) : Prop :=
  ∃ δ ∈ deltaSeqSetWith A hb, ∃ (x : ℕ → ℕ → L12With A hb) (y : ℕ → L12With A hb),
    (∀ n k : ℕ, δ k • F n = Boehmian.embed (x n k)) ∧
    (∀ k : ℕ, δ k • L = Boehmian.embed (y k)) ∧
    ∀ k : ℕ, Tendsto (fun n ↦ ‖(x n k).toL12.toLpOne - (y k).toL12.toLpOne‖) atTop (𝓝 0)

@[simp] theorem isL1DeltaConvergent_iff (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hb : paramB A ≠ 0) (F : ℕ → BoehmianL12 A hb) (L : BoehmianL12 A hb) :
    IsL1DeltaConvergent A hb F L ↔
      ∃ δ ∈ deltaSeqSetWith A hb, ∃ (x : ℕ → ℕ → L12With A hb) (y : ℕ → L12With A hb),
        (∀ n k : ℕ, δ k • F n = Boehmian.embed (x n k)) ∧
        (∀ k : ℕ, δ k • L = Boehmian.embed (y k)) ∧
        ∀ k : ℕ, Tendsto (fun n ↦ ‖(x n k).toL12.toLpOne - (y k).toL12.toLpOne‖) atTop (𝓝 0) :=
  Iff.rfl

/-- Constant sequences are $L^1$-$\delta$-convergent in $\mathcal{B}_{\mathcal{L}^{1,2}}$. -/
theorem isL1DeltaConvergent_const {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    (L : BoehmianL12 A hb) : IsL1DeltaConvergent A hb (fun _ ↦ L) L := by
  induction L using Boehmian.ind with
  | h p =>
    refine ⟨p.den, p.den_mem, fun _ k ↦ p.num k, p.num,
      fun _ k ↦ Boehmian.den_smul_mk p k, fun k ↦ Boehmian.den_smul_mk p k, fun k ↦ ?_⟩
    simp only [sub_self, norm_zero, tendsto_const_nhds]

/-- Producer lemma for `IsL1DeltaConvergent`: any $L^1$-convergent sequence in
$\mathcal{L}^{1,2}(\mathbb{R})$ embeds into an $L^1$-$\delta$-convergent sequence in
$\mathcal{B}_{\mathcal{L}^{1,2}}$. -/
theorem isL1DeltaConvergent_embed {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    {f : ℕ → L12} {g : L12}
    (hf : Tendsto (fun n ↦ ‖(f n).toLpOne - g.toLpOne‖) atTop (𝓝 0)) :
    IsL1DeltaConvergent A hb (fun n ↦ embedL12 A hb (f n)) (embedL12 A hb g) := by
  let δ : ℕ → L12With A hb := fun k ↦ ⟨smoothDeltaSeq A k⟩
  have hδ : δ ∈ deltaSeqSetWith A hb :=
    mem_deltaSeqSetWith_iff.mpr (mem_deltaSeqSet_iff.mp (smoothDeltaSeq_mem_deltaSeqSet A))
  refine ⟨δ, hδ, fun n k ↦ δ k • ⟨f n⟩, fun k ↦ δ k • ⟨g⟩,
    fun n k ↦ by dsimp only; rw [embedL12_apply, Boehmian.smul_embed],
    fun k ↦ by dsimp only; rw [embedL12_apply, Boehmian.smul_embed], fun k ↦ ?_⟩
  have hle : ∀ n : ℕ,
      ‖(δ k • (⟨f n⟩ : L12With A hb)).toL12.toLpOne -
        (δ k • (⟨g⟩ : L12With A hb)).toL12.toLpOne‖ ≤
        ‖(smoothDeltaSeq A k).toLpOne‖ * ‖(f n).toLpOne - g.toLpOne‖ := fun n ↦ by
    have hsub : (δ k • (⟨f n⟩ : L12With A hb)).toL12.toLpOne -
        (δ k • (⟨g⟩ : L12With A hb)).toL12.toLpOne =
        (L12.lctConv A (smoothDeltaSeq A k) (f n - g)).toLpOne := by
      rw [← L12.toLpOneLinearMap_apply, ← L12.toLpOneLinearMap_apply, ← map_sub,
        L12.toLpOneLinearMap_apply]
      congr 1
      change L12.lctConv A (smoothDeltaSeq A k) (f n) - L12.lctConv A (smoothDeltaSeq A k) g =
        L12.lctConv A (smoothDeltaSeq A k) (f n - g)
      rw [sub_eq_add_neg, sub_eq_add_neg (f n) g, L12.lctConv_add_right,
        show L12.lctConv A (smoothDeltaSeq A k) (-g) = -L12.lctConv A (smoothDeltaSeq A k) g by
          simpa using L12.lctConv_smul_right A (-1) (smoothDeltaSeq A k) g]
    rw [hsub, Lp.norm_def, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)) ?_
    calc
      eLpNorm ((L12.lctConv A (smoothDeltaSeq A k) (f n - g)).toLpOne : ℝ → ℂ) 1 volume
        = eLpNorm (lctConvFun A (smoothDeltaSeq A k : ℝ → ℂ) ((f n - g : L12) : ℝ → ℂ)) 1 volume :=
          eLpNorm_congr_ae
            ((L12.lctConv A (smoothDeltaSeq A k) (f n - g)).coeFn_toLpOne.trans
              (L12.coeFn_lctConv A (smoothDeltaSeq A k) (f n - g)))
      _ ≤ eLpNorm (smoothDeltaSeq A k : ℝ → ℂ) 1 volume *
            eLpNorm ((f n - g : L12) : ℝ → ℂ) 1 volume :=
          eLpNorm_lctConvFun_le A (smoothDeltaSeq A k).integrable.aestronglyMeasurable
            (f n - g).integrable.aestronglyMeasurable le_rfl
      _ = eLpNorm ((smoothDeltaSeq A k).toLpOne : ℝ → ℂ) 1 volume *
            eLpNorm (((f n).toLpOne - g.toLpOne : Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ)
              1 volume := by
          rw [eLpNorm_congr_ae (smoothDeltaSeq A k).coeFn_toLpOne.symm]
          congr 1
          refine eLpNorm_congr_ae ?_
          filter_upwards [L12.coeFn_sub (f n) g, Lp.coeFn_sub (f n).toLpOne g.toLpOne,
            (f n).coeFn_toLpOne, g.coeFn_toLpOne] with t h1 h2 h3 h4
          rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hle ?_
  simpa only [mul_zero] using (tendsto_const_nhds (x := ‖(smoothDeltaSeq A k).toLpOne‖)).mul hf

/-- Repaired Theorem 3.5 ($L^1$-$\delta$-continuity counterpart, lines 178–181): under
`IsL1DeltaConvergent A hb F L`, `lctBoehmianCont A hb (F n)` converges uniformly on every
compact set `K ⊆ ℝ` to `lctBoehmianCont A hb L`. -/
theorem tendstoUniformlyOn_lctBoehmianCont_of_l1DeltaConvergent
    {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    {F : ℕ → BoehmianL12 A hb} {L : BoehmianL12 A hb}
    (hconv : IsL1DeltaConvergent A hb F L) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n u ↦ lctBoehmianCont A hb (F n) u)
      (lctBoehmianCont A hb L) atTop K := by
  rcases hconv with ⟨δ, hδ, x, y, hx, hy, hlim⟩
  have hunif := tendstoUniformlyOn_lctChi_mul_lctFun_deltaSeq hb (mem_deltaSeqSetWith_iff.mp hδ) hK
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif (1 / 2) (by norm_num)).exists
  let C : ℝ := 2 * ‖MeasureTheory.lctNormConst (paramB A)‖ + 1; have hC : 0 < C := by positivity
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (hlim k) (ε / C) (div_pos hε hC)] with n hn u hu
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hn
  have hden_ge : (1 / 2 : ℝ) ≤ ‖lctChi A u * lctFun A (δ k).toL12 u‖ := by
    have hdu := hk u hu; rw [dist_eq_norm] at hdu
    have htri := norm_sub_norm_le (1 : ℂ) (lctChi A u * lctFun A (δ k).toL12 u)
    rw [norm_one] at htri; linarith
  have hden_ne : lctChi A u * lctFun A (δ k).toL12 u ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hden_ge; norm_num at hden_ge
  let d : L12 := (y k).toL12 - (x n k).toL12
  have hact : ∀ (G : BoehmianL12 A hb) (z : L12With A hb), δ k • G = Boehmian.embed z →
      (lctChi A u * lctFun A (δ k).toL12 u) * lctBoehmianCont A hb G u =
        lctFun A z.toL12 u := fun G z hz ↦ by
    rw [← lctBoehmianCont_action (δ k) G u, hz, ← L12With.ofL12_toL12 z,
      ← embedL12_apply, lctBoehmianCont_embed]
  have hdiv : lctBoehmianCont A hb L u - lctBoehmianCont A hb (F n) u =
      lctFun A d u / (lctChi A u * lctFun A (δ k).toL12 u) :=
    eq_div_of_mul_eq hden_ne (by
      rw [mul_comm, mul_sub, hact L (y k) (hy k), hact (F n) (x n k) (hx n k), ← Pi.sub_apply,
        ← lctFun_sub (y k).toL12.integrable (x n k).toL12.integrable,
        ← lctFun_congr_ae hb (L12.coeFn_sub (y k).toL12 (x n k).toL12) u])
  have hl1_eq : ∫ t : ℝ, ‖d t‖ = ‖(x n k).toL12.toLpOne - (y k).toL12.toLpOne‖ := by
    rw [← L12.norm_toLpOne_eq_integral, show d = (y k).toL12 - (x n k).toL12 from rfl,
      ← L12.toLpOneLinearMap_apply, map_sub, L12.toLpOneLinearMap_apply,
      L12.toLpOneLinearMap_apply, norm_sub_rev]
  rw [dist_eq_norm, hdiv, norm_div]
  have hnum := norm_lctFun_le_integral_norm hb d u; rw [hl1_eq] at hnum
  calc ‖lctFun A d u‖ / ‖lctChi A u * lctFun A (δ k).toL12 u‖
      ≤ (‖MeasureTheory.lctNormConst (paramB A)‖ *
          ‖(x n k).toL12.toLpOne - (y k).toL12.toLpOne‖) / (1 / 2) :=
        div_le_div₀ (by positivity) hnum (by norm_num) hden_ge
    _ ≤ C * ‖(x n k).toL12.toLpOne - (y k).toL12.toLpOne‖ := by
        rw [div_eq_mul_inv, inv_div, show (‖MeasureTheory.lctNormConst (paramB A)‖ *
            ‖(x n k).toL12.toLpOne - (y k).toL12.toLpOne‖) * (2 / 1) =
            (2 * ‖MeasureTheory.lctNormConst (paramB A)‖) *
            ‖(x n k).toL12.toLpOne - (y k).toL12.toLpOne‖ by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hn hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

end Papers.arxiv_1710_04864
end
