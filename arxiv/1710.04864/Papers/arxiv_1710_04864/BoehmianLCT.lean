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

public import PaperLib.Analysis.HarmonicAnalysis.BoehmianSpace
public import Papers.arxiv_1710_04864.DeltaSequences

import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Boehmian Spaces and the Linear Canonical Transform for Boehmians

This module formalizes Section 3 up to Definition 3.4 (lines 110–159) of S. K. Panchal and
Pravinkumar V. Dole, *"Linear Canonical Transform On Boehmian Space"* (`arXiv:1710.04864v1`).

## Main declarations

- `Papers.arxiv_1710_04864.L12With`, `BoehmianL12`: the space $\mathcal{L}^{1,2}(\mathbb{R})$
  equipped with $*^A$ multiplication and the Boehmian space $\mathcal{B}_{\mathcal{L}^{1,2}}$
  constructed via `HarmonicAnalysis.Boehmian`.
- `Papers.arxiv_1710_04864.C0L2`, `C0L2With`: the space $C_0(\mathbb{R}) \cap L^2(\mathbb{R})$
  equipped with the chirped product $(\varphi \odot_A \psi)(u) = \chi_A(u)\,\varphi(u)\,\psi(u)$.
- `Papers.arxiv_1710_04864.c0MulLpTwo`, `chirpMulLpTwo`: $L^2$-module operations for pointwise
  and chirped $C_0(\mathbb{R})$ multiplication (Lemmas 3.2 and 3.3, lines 128–131).
- `Papers.arxiv_1710_04864.deltaRangeSeqSet`, `tendsto_chirpMulLpTwo_deltaRange`,
  `deltaRangeSeqSet_mul_mem`: the range delta family $\bigtriangledown_0$ together with repaired
  Lemmas 3.5 and 3.6 (lines 127, 135–140).
- `Papers.arxiv_1710_04864.BoehmianRange`, `lctBoehmian`: the range Boehmian space
  $\mathcal{B}_{\bigtriangledown}$ and Definition 3.3 (lines 141–147), $\mathcal{L}_A :
  \mathcal{B}_{\mathcal{L}^{1,2}} \to \mathcal{B}_{\bigtriangledown}$, built via
  `HarmonicAnalysis.Boehmian.map`.
- `Papers.arxiv_1710_04864.tendstoUniformlyOn_lctBoehmianCont`, `lctBoehmianCont`:
  Lemma 3.7 and Definition 3.4 (lines 148–159), defining $\mathcal{L}_A[F]$ in
  $C(\mathbb{R}, \mathbb{C})$ as the locally uniform limit of $\mathcal{L}_A(f_n)$.
-/

public section

noncomputable section

namespace Papers.arxiv_1710_04864

open MeasureTheory Complex Filter Set Topology ContinuousLinearMap HarmonicAnalysis
open scoped Real ENNReal FourierTransform Convolution Matrix.SpecialLinearGroup ZeroAtInfty

/-! ### Domain Boehmian space $\mathcal{B}_{\mathcal{L}^{1,2}}$ (lines 110–117) -/

/-- Parameter-indexed copy of `L12` carrying the commutative non-unital ring multiplication `*ᵀ`
(`L12.lctConv A`) and delta-family instance required for `HarmonicAnalysis.Boehmian`. -/
structure L12With (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (_hb : paramB A ≠ 0) : Type where
  /-- Construct an element of `L12With A hb` from `L12`. -/
  ofL12 ::
  /-- Underlying element of `L12`. -/
  toL12 : L12

namespace L12With

variable {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}

@[ext]
theorem ext {f g : L12With A hb} (h : f.toL12 = g.toL12) : f = g := by
  cases f; cases g; simp only [ofL12.injEq]; exact h

@[simp]
theorem toL12_ofL12 (f : L12) : (⟨f⟩ : L12With A hb).toL12 = f := by rfl

@[simp]
theorem ofL12_toL12 (f : L12With A hb) : ofL12 f.toL12 = f := by
  cases f; rfl

instance instZero : Zero (L12With A hb) := ⟨⟨0⟩⟩
instance instAdd : Add (L12With A hb) := ⟨fun f g ↦ ⟨f.toL12 + g.toL12⟩⟩
instance instNeg : Neg (L12With A hb) := ⟨fun f ↦ ⟨-f.toL12⟩⟩
instance instSub : Sub (L12With A hb) := ⟨fun f g ↦ ⟨f.toL12 - g.toL12⟩⟩
instance instSMulComplex : SMul ℂ (L12With A hb) := ⟨fun c f ↦ ⟨c • f.toL12⟩⟩
instance instMul : Mul (L12With A hb) := ⟨fun f g ↦ ⟨L12.lctConv A f.toL12 g.toL12⟩⟩

@[simp] theorem toL12_zero : (0 : L12With A hb).toL12 = 0 := by rfl
@[simp] theorem toL12_add (f g : L12With A hb) : (f + g).toL12 = f.toL12 + g.toL12 := by rfl
@[simp] theorem toL12_neg (f : L12With A hb) : (-f).toL12 = -f.toL12 := by rfl
@[simp] theorem toL12_sub (f g : L12With A hb) : (f - g).toL12 = f.toL12 - g.toL12 := by rfl
@[simp] theorem toL12_smul (c : ℂ) (f : L12With A hb) :
    (c • f).toL12 = c • f.toL12 := by rfl
@[simp] theorem toL12_mul (f g : L12With A hb) :
    (f * g).toL12 = L12.lctConv A f.toL12 g.toL12 := by rfl

instance instAddCommGroup : AddCommGroup (L12With A hb) where
  add := (· + ·)
  add_assoc f g h := ext (add_assoc f.toL12 g.toL12 h.toL12)
  zero := 0
  zero_add f := ext (zero_add f.toL12)
  add_zero f := ext (add_zero f.toL12)
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg f g := ext (sub_eq_add_neg f.toL12 g.toL12)
  neg_add_cancel f := ext (neg_add_cancel f.toL12)
  add_comm f g := ext (add_comm f.toL12 g.toL12)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModuleComplex : Module ℂ (L12With A hb) where
  smul := (· • ·)
  one_smul f := ext (one_smul ℂ f.toL12)
  mul_smul c d f := ext (mul_smul c d f.toL12)
  smul_zero c := ext (smul_zero c)
  smul_add c f g := ext (smul_add c f.toL12 g.toL12)
  add_smul c d f := ext (add_smul c d f.toL12)
  zero_smul f := ext (zero_smul ℂ f.toL12)

/-- Linear equivalence `L12With A hb ≃ₗ[ℂ] L12`. -/
def toL12LinearEquiv : L12With A hb ≃ₗ[ℂ] L12 where
  toFun := toL12
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := ofL12
  left_inv f := ofL12_toL12 f
  right_inv _ := rfl

instance instNormedAddCommGroup : NormedAddCommGroup (L12With A hb) :=
  NormedAddCommGroup.induced (L12With A hb) L12
    toL12LinearEquiv.toLinearMap toL12LinearEquiv.injective

instance instNormedSpaceComplex : NormedSpace ℂ (L12With A hb) where
  norm_smul_le c f := by
    change ‖c • f.toL12‖ ≤ ‖c‖ * ‖f.toL12‖
    exact (norm_smul c f.toL12).le

theorem norm_eq (f : L12With A hb) : ‖f‖ = ‖f.toL12‖ := by rfl

theorem tendsto_iff {ι : Type*} {l : Filter ι} {f : ι → L12With A hb} {g : L12With A hb} :
    Tendsto f l (𝓝 g) ↔ Tendsto (fun i ↦ (f i).toL12) l (𝓝 g.toL12) := by
  simp only [Metric.tendsto_nhds, dist_eq_norm, ← toL12_sub, norm_eq]

instance instNonUnitalCommRing : NonUnitalCommRing (L12With A hb) where
  toAddCommGroup := instAddCommGroup
  mul := (· * ·)
  left_distrib f g h := ext (L12.lctConv_add_right A f.toL12 g.toL12 h.toL12)
  right_distrib f g h := ext (L12.lctConv_add_left A f.toL12 g.toL12 h.toL12)
  zero_mul f := ext (L12.lctConv_zero_left A f.toL12)
  mul_zero f := ext (L12.lctConv_zero_right A f.toL12)
  mul_assoc f g h := ext (L12.lctConv_assoc A f.toL12 g.toL12 h.toL12)
  mul_comm f g := ext (L12.lctConv_comm A f.toL12 g.toL12)

instance instSMulCommClass : SMulCommClass ℂ (L12With A hb) (L12With A hb) where
  smul_comm c f g := ext (by
    change c • L12.lctConv A f.toL12 g.toL12 = L12.lctConv A f.toL12 (c • g.toL12)
    exact (L12.lctConv_smul_right A c f.toL12 g.toL12).symm)

theorem continuous_mul_right (f : L12With A hb) : Continuous (fun g : L12With A hb ↦ f • g) := by
  rw [continuous_iff_continuousAt]
  intro g
  rw [ContinuousAt, tendsto_iff]
  have hc : Continuous (fun x : L12 ↦ L12.lctConv A f.toL12 x) :=
    L12.continuous_lctConv_right A f.toL12
  exact (hc.continuousAt.tendsto).comp (tendsto_iff.mp tendsto_id)

end L12With

/-- The delta-sequence family $\bigtriangledown$ viewed inside `L12With A hb`. -/
def deltaSeqSetWith (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0) :
    Set (ℕ → L12With A hb) :=
  {δ | IsDeltaSeq A (fun n ↦ (δ n).toL12)}

@[simp]
theorem mem_deltaSeqSetWith_iff {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    {δ : ℕ → L12With A hb} :
    δ ∈ deltaSeqSetWith A hb ↔ IsDeltaSeq A (fun n ↦ (δ n).toL12) := Iff.rfl

instance instIsDeltaFamilyL12With (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0) :
    IsDeltaFamily (L12With A hb) (deltaSeqSetWith A hb) where
  nonempty :=
    ⟨fun n ↦ ⟨smoothDeltaSeq A n⟩,
      mem_deltaSeqSetWith_iff.mpr (mem_deltaSeqSet_iff.mp (smoothDeltaSeq_mem_deltaSeqSet A))⟩
  mul_mem hφ hψ :=
    mem_deltaSeqSetWith_iff.mpr
      ((mem_deltaSeqSetWith_iff.mp hφ).lctConv (mem_deltaSeqSetWith_iff.mp hψ))
  cancel := fun {_} hφ {_ _} h ↦
    L12With.ext (lctConv_deltaSeq_cancel hb (mem_deltaSeqSetWith_iff.mp hφ)
      fun n ↦ congrArg L12With.toL12 (h n))

/-- The Boehmian space $\mathcal{B}_{\mathcal{L}^{1,2}} =
\mathcal{B}(\mathcal{L}^{1,2}(\mathbb{R}), \bigtriangledown, *^A)$ (lines 110–111). -/
abbrev BoehmianL12 (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0) : Type :=
  HarmonicAnalysis.Boehmian (L12With A hb) (deltaSeqSetWith A hb)

/-- Canonical linear embedding $\mathcal{L}^{1,2}(\mathbb{R}) \hookrightarrow
\mathcal{B}_{\mathcal{L}^{1,2}}$ sending $f \mapsto [(f *^A \delta_n) / \delta_n]$. -/
def embedL12 (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0) :
    L12 →ₗ[ℂ] BoehmianL12 A hb where
  toFun f := Boehmian.embed (L12With.ofL12 f)
  map_add' _ _ := map_add Boehmian.embed _ _
  map_smul' c f := by
    change Boehmian.embed (c • L12With.ofL12 f) = c • Boehmian.embed (L12With.ofL12 f)
    exact Boehmian.embed_smul c (L12With.ofL12 f)

@[simp]
theorem embedL12_apply {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0} (f : L12) :
    embedL12 A hb f = Boehmian.embed (L12With.ofL12 f) := by rfl

theorem embedL12_injective (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0) :
    Function.Injective (embedL12 A hb) := by
  intro f g hfg
  exact congrArg L12With.toL12 (Boehmian.embed_injective hfg)

theorem boehmianL12_isDeltaConvergent_unique {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {hb : paramB A ≠ 0} {F : ℕ → BoehmianL12 A hb} {L₁ L₂ : BoehmianL12 A hb}
    (h₁ : Boehmian.IsDeltaConvergent F L₁) (h₂ : Boehmian.IsDeltaConvergent F L₂) :
    L₁ = L₂ :=
  Boehmian.isDeltaConvergent_unique (fun s ↦ L12With.continuous_mul_right s) h₁ h₂

/-! ### The space $C_0(\mathbb{R}) \cap L^2(\mathbb{R})$ and Lemmas 3.2–3.3 (lines 127–131) -/

/-- The intersection $C_0(\mathbb{R}) \cap L^2(\mathbb{R})$ of continuous functions vanishing at
infinity that are square-integrable on $\mathbb{R}$ (line 127). -/
structure C0L2 : Type where
  /-- Underlying continuous function vanishing at infinity. -/
  toZeroAtInfty : C₀(ℝ, ℂ)
  /-- Proof of square-integrability on $\mathbb{R}$. -/
  memLp_two : MemLp (toZeroAtInfty : ℝ → ℂ) 2 volume

namespace C0L2

instance instCoeFun : CoeFun C0L2 (fun _ ↦ ℝ → ℂ) where
  coe φ := φ.toZeroAtInfty

@[ext]
theorem ext {φ ψ : C0L2} (h : (φ : ℝ → ℂ) = (ψ : ℝ → ℂ)) : φ = ψ := by
  cases φ; cases ψ
  simp only [mk.injEq]
  exact DFunLike.coe_injective h

/-- Embed `C0L2` into $L^2(\mathbb{R})$. -/
def toLpTwo (φ : C0L2) : Lp ℂ 2 (volume : Measure ℝ) :=
  φ.memLp_two.toLp φ

theorem coeFn_toLpTwo (φ : C0L2) : (φ.toLpTwo : ℝ → ℂ) =ᵐ[volume] (φ : ℝ → ℂ) :=
  φ.memLp_two.coeFn_toLp

instance instZero : Zero C0L2 where
  zero := ⟨0, MemLp.zero⟩

instance instAdd : Add C0L2 where
  add φ ψ := ⟨φ.toZeroAtInfty + ψ.toZeroAtInfty, φ.memLp_two.add ψ.memLp_two⟩

instance instNeg : Neg C0L2 where
  neg φ := ⟨-φ.toZeroAtInfty, φ.memLp_two.neg⟩

instance instSub : Sub C0L2 where
  sub φ ψ := ⟨φ.toZeroAtInfty - ψ.toZeroAtInfty, φ.memLp_two.sub ψ.memLp_two⟩

instance instSMulComplex : SMul ℂ C0L2 where
  smul c φ := ⟨c • φ.toZeroAtInfty, φ.memLp_two.const_smul c⟩

@[simp] theorem coe_zero : ((0 : C0L2) : ℝ → ℂ) = 0 := by rfl
@[simp] theorem coe_add (φ ψ : C0L2) : ((φ + ψ : C0L2) : ℝ → ℂ) = (φ : ℝ → ℂ) + ψ := by rfl
@[simp] theorem coe_neg (φ : C0L2) : ((-φ : C0L2) : ℝ → ℂ) = -(φ : ℝ → ℂ) := by rfl
@[simp] theorem coe_sub (φ ψ : C0L2) : ((φ - ψ : C0L2) : ℝ → ℂ) = (φ : ℝ → ℂ) - ψ := by rfl
@[simp] theorem coe_smul (c : ℂ) (φ : C0L2) :
    ((c • φ : C0L2) : ℝ → ℂ) = c • (φ : ℝ → ℂ) := by rfl

instance instAddCommGroup : AddCommGroup C0L2 where
  add := (· + ·)
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero := 0
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModuleComplex : Module ℂ C0L2 where
  smul := (· • ·)
  one_smul _ := ext (one_smul ℂ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul ℂ _)

end C0L2

private theorem memLp_two_mul_of_bounded {h : ℝ → ℂ} (hh_cont : Continuous h)
    (C : ℝ) (hh_bnd : ∀ u : ℝ, ‖h u‖ ≤ C) {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    MemLp (fun u ↦ h u * g u) 2 volume := by
  refine MemLp.mono' (hg.norm.const_mul (max C 0))
    (hh_cont.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with u
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hh_bnd u).trans (le_max_left C 0)) (norm_nonneg _)

/-- Repaired Lemma 3.2(i) (line 128): pointwise product $g \cdot \varphi \in L^2(\mathbb{R})$ for
$g \in L^2(\mathbb{R})$ and $\varphi \in C_0(\mathbb{R})$. -/
def c0MulLpTwo (φ : C₀(ℝ, ℂ)) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_two_mul_of_bounded φ.continuous ‖φ.toBCF‖
    (fun u ↦ φ.toBCF.norm_coe_le_norm u) (Lp.memLp g)).toLp (fun u ↦ φ u * g u)

theorem coeFn_c0MulLpTwo (φ : C₀(ℝ, ℂ)) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (c0MulLpTwo φ g : ℝ → ℂ) =ᵐ[volume] fun u ↦ φ u * g u :=
  (memLp_two_mul_of_bounded φ.continuous ‖φ.toBCF‖
    (fun u ↦ φ.toBCF.norm_coe_le_norm u) (Lp.memLp g)).coeFn_toLp

/-- Repaired Lemma 3.2(ii) (line 128, fixing the paper's `f·φ + f·φ` typo):
$(g_1 + g_2) \cdot \varphi = g_1 \cdot \varphi + g_2 \cdot \varphi$. -/
theorem c0MulLpTwo_add_left (φ : C₀(ℝ, ℂ)) (g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    c0MulLpTwo φ (g₁ + g₂) = c0MulLpTwo φ g₁ + c0MulLpTwo φ g₂ := by
  apply Lp.ext
  filter_upwards [coeFn_c0MulLpTwo φ (g₁ + g₂),
    Lp.coeFn_add (c0MulLpTwo φ g₁) (c0MulLpTwo φ g₂),
    coeFn_c0MulLpTwo φ g₁, coeFn_c0MulLpTwo φ g₂, Lp.coeFn_add g₁ g₂] with u h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]

/-- Repaired Lemma 3.2(iii) (line 128, fixing the paper's `α(f·φ)` typo):
$(\lambda g) \cdot \varphi = \lambda (g \cdot \varphi)$. -/
theorem c0MulLpTwo_smul_left (φ : C₀(ℝ, ℂ)) (c : ℂ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    c0MulLpTwo φ (c • g) = c • c0MulLpTwo φ g := by
  apply Lp.ext
  filter_upwards [coeFn_c0MulLpTwo φ (c • g), Lp.coeFn_smul c (c0MulLpTwo φ g),
    coeFn_c0MulLpTwo φ g, Lp.coeFn_smul c g] with u h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply, smul_eq_mul]
  ring

/-- Lemma 3.2(iv) (line 128): $g \cdot (\varphi \cdot \psi) = (g \cdot \varphi) \cdot \psi$. -/
theorem c0MulLpTwo_mul (φ ψ : C₀(ℝ, ℂ)) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    c0MulLpTwo (φ * ψ) g = c0MulLpTwo ψ (c0MulLpTwo φ g) := by
  apply Lp.ext
  filter_upwards [coeFn_c0MulLpTwo (φ * ψ) g, coeFn_c0MulLpTwo ψ (c0MulLpTwo φ g),
    coeFn_c0MulLpTwo φ g] with u h1 h2 h3
  rw [h1, h2, h3, FunLike.coe_mul, Pi.mul_apply]
  ring

theorem norm_c0MulLpTwo_le (φ : C₀(ℝ, ℂ)) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖c0MulLpTwo φ g‖ ≤ ‖φ.toBCF‖ * ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  have hmeas : AEStronglyMeasurable (fun u ↦ φ u * g u) volume :=
    φ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  have hle : eLpNorm (c0MulLpTwo φ g : ℝ → ℂ) 2 volume ≤
      ENNReal.ofReal ‖φ.toBCF‖ * eLpNorm (g : ℝ → ℂ) 2 volume := by
    calc
      eLpNorm (c0MulLpTwo φ g : ℝ → ℂ) 2 volume
        = eLpNorm (fun u ↦ φ u * g u) 2 volume := eLpNorm_congr_ae (coeFn_c0MulLpTwo φ g)
      _ ≤ eLpNorm (‖φ.toBCF‖ • fun u ↦ ‖g u‖) 2 volume := by
          refine eLpNorm_mono_real hmeas fun u ↦ ?_
          rw [norm_mul, Pi.smul_apply, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (φ.toBCF.norm_coe_le_norm u) (norm_nonneg _)
      _ = ENNReal.ofReal ‖φ.toBCF‖ * eLpNorm (g : ℝ → ℂ) 2 volume := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (norm_nonneg _), eLpNorm_norm]
          exact Lp.aestronglyMeasurable g
  calc
    (eLpNorm (c0MulLpTwo φ g : ℝ → ℂ) 2 volume).toReal
      ≤ (ENNReal.ofReal ‖φ.toBCF‖ * eLpNorm (g : ℝ → ℂ) 2 volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g)) hle
    _ = ‖φ.toBCF‖ * (eLpNorm (g : ℝ → ℂ) 2 volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]

/-- Lemma 3.3 (lines 130–131): if $f_n \to f$ in $L^2(\mathbb{R})$ and
$\varphi \in C_0(\mathbb{R})$, then $f_n \cdot \varphi \to f \cdot \varphi$ in $L^2(\mathbb{R})$. -/
theorem tendsto_c0MulLpTwo (φ : C₀(ℝ, ℂ)) {f : ℕ → Lp ℂ 2 (volume : Measure ℝ)}
    {g : Lp ℂ 2 (volume : Measure ℝ)} (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n ↦ c0MulLpTwo φ (f n)) atTop (𝓝 (c0MulLpTwo φ g)) := by
  let T : Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    { toFun := c0MulLpTwo φ
      map_add' := c0MulLpTwo_add_left φ
      map_smul' := c0MulLpTwo_smul_left φ }
  exact ((T.mkContinuous ‖φ.toBCF‖ (norm_c0MulLpTwo_le φ)).continuous.tendsto g).comp hf

/-- The linear canonical transform maps `L12` linearly into `C0L2` for $b \neq 0$. -/
def lctC0L2 (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0) :
    L12 →ₗ[ℂ] C0L2 where
  toFun f :=
    ⟨lctZeroAtInfty hb f.integrable,
      (Lp.memLp (MeasureTheory.lct1DLIE A f.toLpTwo)).ae_eq
        ((coeFn_lct1DLIE_of_l12 A f).trans
          (.of_forall fun u ↦ (coe_lctZeroAtInfty hb f.integrable u).symm))⟩
  map_add' f g := by
    apply C0L2.ext
    ext u
    simp only [C0L2.coe_add, Pi.add_apply, coe_lctZeroAtInfty]
    rw [lctFun_congr_ae hb (L12.coeFn_add f g) u,
      lctFun_add f.integrable g.integrable, Pi.add_apply]
  map_smul' c f := by
    apply C0L2.ext
    ext u
    simp only [C0L2.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, coe_lctZeroAtInfty]
    rw [lctFun_congr_ae hb (L12.coeFn_smul c f) u,
      lctFun_smul A c f, Pi.smul_apply, smul_eq_mul]

@[simp]
theorem lctC0L2_apply {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (f : L12) (u : ℝ) : lctC0L2 A hb f u = lctFun A f u :=
  coe_lctZeroAtInfty hb f.integrable u

theorem coeFn_lct1DLIE_eq_lctC0L2 {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (f : L12) :
    (⇑(MeasureTheory.lct1DLIE A f.toLpTwo) : ℝ → ℂ) =ᵐ[volume] lctC0L2 A hb f :=
  (coeFn_lct1DLIE_of_l12 A f).trans (.of_forall fun u ↦ (lctC0L2_apply f u).symm)

/-! ### Chirped product $\odot_A$, range Boehmian space $\mathcal{B}_{\bigtriangledown}$, and
Definition 3.3 -/

/-- Parameter-indexed copy of `C0L2` equipped with the chirped multiplication
$(\varphi \odot_A \psi)(u) = \chi_A(u)\,\varphi(u)\,\psi(u)$ required by Theorem 1.1 and
Lemmas 3.5–3.6. -/
structure C0L2With (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (_hb : paramB A ≠ 0) : Type where
  /-- Construct an element of `C0L2With A hb` from `C0L2`. -/
  ofC0L2 ::
  /-- Underlying element of `C0L2`. -/
  toC0L2 : C0L2

namespace C0L2With

variable {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}

instance instCoeFun : CoeFun (C0L2With A hb) (fun _ ↦ ℝ → ℂ) where
  coe φ := φ.toC0L2

@[ext]
theorem ext {φ ψ : C0L2With A hb} (h : (φ : ℝ → ℂ) = (ψ : ℝ → ℂ)) : φ = ψ := by
  cases φ; cases ψ; simp only [ofC0L2.injEq]; exact C0L2.ext h

@[simp]
theorem toC0L2_ofC0L2 (φ : C0L2) : (⟨φ⟩ : C0L2With A hb).toC0L2 = φ := by rfl

private theorem tendsto_chirp_mul_cocompact {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (_hb : paramB A ≠ 0) (φ ψ : C0L2) :
    Tendsto (fun u : ℝ ↦ lctChi A u * φ u * ψ u) (cocompact ℝ) (𝓝 0) := by
  have hlim := ψ.toZeroAtInfty.zero_at_infty'
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  let M : ℝ := ‖lctConvConst (paramB A)‖ * ‖φ.toZeroAtInfty.toBCF‖ + 1
  have hM : 0 < M := by positivity
  filter_upwards [hlim (ε / M) (div_pos hε hM)] with u hu
  rw [dist_zero_right] at hu ⊢
  rw [norm_mul, norm_mul, lctChi_apply, norm_mul, norm_lctChirp, mul_one]
  have hbnd : ‖lctConvConst (paramB A)‖ * ‖φ u‖ < M := by
    have h1 := mul_le_mul_of_nonneg_left (φ.toZeroAtInfty.toBCF.norm_coe_le_norm u)
      (norm_nonneg (lctConvConst (paramB A)))
    have hcoe : φ.toZeroAtInfty.toBCF u = φ u := rfl
    rw [hcoe] at h1
    linarith
  calc
    ‖lctConvConst (paramB A)‖ * ‖φ u‖ * ‖ψ u‖
      ≤ M * ‖ψ u‖ := mul_le_mul_of_nonneg_right hbnd.le (norm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hu hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- Chirped multiplication on `C0L2`:
$(\varphi \odot_A \psi)(u) = \chi_A(u)\,\varphi(u)\,\psi(u)$. -/
def chirpMulC0L2 (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0)
    (φ ψ : C0L2) : C0L2 where
  toZeroAtInfty :=
    ⟨⟨fun u ↦ lctChi A u * φ u * ψ u,
      ((continuous_lctChi A).mul φ.toZeroAtInfty.continuous).mul ψ.toZeroAtInfty.continuous⟩,
      tendsto_chirp_mul_cocompact hb φ ψ⟩
  memLp_two := by
    have hmem : MemLp (fun u ↦ (lctChi A u * φ u) * ψ u) 2 volume := by
      refine memLp_two_mul_of_bounded
        (by fun_prop : Continuous fun u : ℝ ↦ lctChi A u * φ u)
        (‖lctConvConst (paramB A)‖ * ‖φ.toZeroAtInfty.toBCF‖) (fun u ↦ ?_) ψ.memLp_two
      rw [norm_mul, lctChi_apply, norm_mul, norm_lctChirp, mul_one]
      exact mul_le_mul_of_nonneg_left (φ.toZeroAtInfty.toBCF.norm_coe_le_norm u) (norm_nonneg _)
    exact hmem.ae_eq (.of_forall fun u ↦ by simp [mul_assoc])

theorem coe_chirpMulC0L2 (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0)
    (φ ψ : C0L2) (u : ℝ) : chirpMulC0L2 A hb φ ψ u = lctChi A u * φ u * ψ u := by rfl

instance instZero : Zero (C0L2With A hb) := ⟨⟨0⟩⟩
instance instAdd : Add (C0L2With A hb) := ⟨fun φ ψ ↦ ⟨φ.toC0L2 + ψ.toC0L2⟩⟩
instance instNeg : Neg (C0L2With A hb) := ⟨fun φ ↦ ⟨-φ.toC0L2⟩⟩
instance instSub : Sub (C0L2With A hb) := ⟨fun φ ψ ↦ ⟨φ.toC0L2 - ψ.toC0L2⟩⟩
instance instSMulComplex : SMul ℂ (C0L2With A hb) := ⟨fun c φ ↦ ⟨c • φ.toC0L2⟩⟩
instance instMul : Mul (C0L2With A hb) := ⟨fun φ ψ ↦ ⟨chirpMulC0L2 A hb φ.toC0L2 ψ.toC0L2⟩⟩

@[simp] theorem coe_zero : ((0 : C0L2With A hb) : ℝ → ℂ) = 0 := by rfl
@[simp] theorem coe_add (φ ψ : C0L2With A hb) :
    ((φ + ψ : C0L2With A hb) : ℝ → ℂ) = (φ : ℝ → ℂ) + ψ := by rfl
@[simp] theorem coe_neg (φ : C0L2With A hb) :
    ((-φ : C0L2With A hb) : ℝ → ℂ) = -(φ : ℝ → ℂ) := by rfl
@[simp] theorem coe_sub (φ ψ : C0L2With A hb) :
    ((φ - ψ : C0L2With A hb) : ℝ → ℂ) = (φ : ℝ → ℂ) - ψ := by rfl
@[simp] theorem coe_smul (c : ℂ) (φ : C0L2With A hb) :
    ((c • φ : C0L2With A hb) : ℝ → ℂ) = c • (φ : ℝ → ℂ) := by rfl
@[simp] theorem coe_mul (φ ψ : C0L2With A hb) (u : ℝ) :
    (φ * ψ : C0L2With A hb) u = lctChi A u * φ u * ψ u :=
  coe_chirpMulC0L2 A hb φ.toC0L2 ψ.toC0L2 u

instance instAddCommGroup : AddCommGroup (C0L2With A hb) where
  add := (· + ·)
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero := 0
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModuleComplex : Module ℂ (C0L2With A hb) where
  smul := (· • ·)
  one_smul _ := ext (one_smul ℂ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul ℂ _)

instance instNonUnitalCommRing : NonUnitalCommRing (C0L2With A hb) where
  toAddCommGroup := instAddCommGroup
  mul := (· * ·)
  left_distrib _ _ _ := ext (funext fun u ↦ by simp only [coe_mul, coe_add, Pi.add_apply]; ring)
  right_distrib _ _ _ := ext (funext fun u ↦ by simp only [coe_mul, coe_add, Pi.add_apply]; ring)
  zero_mul _ := ext (funext fun u ↦ by simp only [coe_mul, coe_zero, Pi.zero_apply]; ring)
  mul_zero _ := ext (funext fun u ↦ by simp only [coe_mul, coe_zero, Pi.zero_apply]; ring)
  mul_assoc _ _ _ := ext (funext fun u ↦ by simp only [coe_mul]; ring)
  mul_comm _ _ := ext (funext fun u ↦ by simp only [coe_mul]; ring)

instance instSMulCommClass : SMulCommClass ℂ (C0L2With A hb) (C0L2With A hb) where
  smul_comm c φ ψ := ext (funext fun u ↦ by
    simp only [coe_smul, coe_mul, Pi.smul_apply, smul_eq_mul]
    ring)

end C0L2With

private theorem memLp_chirp_mul_lpTwo (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (φ : C₀(ℝ, ℂ))
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun u ↦ (lctChi A u * φ u) * g u) 2 volume := by
  refine memLp_two_mul_of_bounded (by fun_prop : Continuous fun u : ℝ ↦ lctChi A u * φ u)
    (‖lctConvConst (paramB A)‖ * ‖φ.toBCF‖) (fun u ↦ ?_) (Lp.memLp g)
  rw [norm_mul, lctChi_apply, norm_mul, norm_lctChirp, mul_one]
  exact mul_le_mul_of_nonneg_left (φ.toBCF.norm_coe_le_norm u) (norm_nonneg _)

/-- Chirped multiplication action $\varphi \odot_A g$ of $\varphi \in C_0(\mathbb{R})$ on
$g \in L^2(\mathbb{R})$: $(\varphi \odot_A g)(u) = \chi_A(u)\,\varphi(u)\,g(u)$. -/
def chirpMulLpTwo (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (φ : C₀(ℝ, ℂ))
    (g : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_chirp_mul_lpTwo A φ g).toLp (fun u ↦ (lctChi A u * φ u) * g u)

theorem coeFn_chirpMulLpTwo (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (φ : C₀(ℝ, ℂ))
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (chirpMulLpTwo A φ g : ℝ → ℂ) =ᵐ[volume] fun u ↦ lctChi A u * φ u * g u :=
  (memLp_chirp_mul_lpTwo A φ g).coeFn_toLp

theorem chirpMulLpTwo_zero (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (φ : C₀(ℝ, ℂ)) :
    chirpMulLpTwo A φ 0 = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_chirpMulLpTwo A φ 0, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with u h1 h2
  rw [h1, h2, Pi.zero_apply, mul_zero]

theorem chirpMulLpTwo_add_right (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (φ : C₀(ℝ, ℂ))
    (g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    chirpMulLpTwo A φ (g₁ + g₂) = chirpMulLpTwo A φ g₁ + chirpMulLpTwo A φ g₂ := by
  apply Lp.ext
  filter_upwards [coeFn_chirpMulLpTwo A φ (g₁ + g₂),
    Lp.coeFn_add (chirpMulLpTwo A φ g₁) (chirpMulLpTwo A φ g₂),
    coeFn_chirpMulLpTwo A φ g₁, coeFn_chirpMulLpTwo A φ g₂,
    Lp.coeFn_add g₁ g₂] with u h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
  ring

theorem chirpMulLpTwo_smul_right (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (φ : C₀(ℝ, ℂ))
    (c : ℂ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    chirpMulLpTwo A φ (c • g) = c • chirpMulLpTwo A φ g := by
  apply Lp.ext
  filter_upwards [coeFn_chirpMulLpTwo A φ (c • g), Lp.coeFn_smul c (chirpMulLpTwo A φ g),
    coeFn_chirpMulLpTwo A φ g, Lp.coeFn_smul c g] with u h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply, smul_eq_mul]
  ring

theorem norm_chirpMulLpTwo_le_of_bound {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {φ : C₀(ℝ, ℂ)} {C : ℝ} (hC_nonneg : 0 ≤ C) (hC : ∀ u : ℝ, ‖lctChi A u * φ u‖ ≤ C)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖chirpMulLpTwo A φ g‖ ≤ C * ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  have hmeas : AEStronglyMeasurable (fun u ↦ lctChi A u * φ u * g u) volume :=
    ((continuous_lctChi A).aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable g)
  have hle : eLpNorm (chirpMulLpTwo A φ g : ℝ → ℂ) 2 volume ≤
      ENNReal.ofReal C * eLpNorm (g : ℝ → ℂ) 2 volume := by
    calc
      eLpNorm (chirpMulLpTwo A φ g : ℝ → ℂ) 2 volume
        = eLpNorm (fun u ↦ lctChi A u * φ u * g u) 2 volume :=
          eLpNorm_congr_ae (coeFn_chirpMulLpTwo A φ g)
      _ ≤ eLpNorm (C • fun u ↦ ‖g u‖) 2 volume := by
          refine eLpNorm_mono_real hmeas fun u ↦ ?_
          rw [norm_mul, Pi.smul_apply, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hC u) (norm_nonneg _)
      _ = ENNReal.ofReal C * eLpNorm (g : ℝ → ℂ) 2 volume := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg hC_nonneg, eLpNorm_norm]
          exact Lp.aestronglyMeasurable g
  calc
    (eLpNorm (chirpMulLpTwo A φ g : ℝ → ℂ) 2 volume).toReal
      ≤ (ENNReal.ofReal C * eLpNorm (g : ℝ → ℂ) 2 volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g)) hle
    _ = C * (eLpNorm (g : ℝ → ℂ) 2 volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nonneg]

theorem norm_chirpMulLpTwo_le (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (φ : C₀(ℝ, ℂ))
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖chirpMulLpTwo A φ g‖ ≤ (‖lctConvConst (paramB A)‖ * ‖φ.toBCF‖) * ‖g‖ := by
  refine norm_chirpMulLpTwo_le_of_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun u ↦ ?_) g
  rw [norm_mul, lctChi_apply, norm_mul, norm_lctChirp, mul_one]
  exact mul_le_mul_of_nonneg_left (φ.toBCF.norm_coe_le_norm u) (norm_nonneg _)

theorem continuous_chirpMulLpTwo (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (φ : C₀(ℝ, ℂ)) :
    Continuous (fun g : Lp ℂ 2 (volume : Measure ℝ) ↦ chirpMulLpTwo A φ g) := by
  let T : Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    { toFun := chirpMulLpTwo A φ
      map_add' := chirpMulLpTwo_add_right A φ
      map_smul' := chirpMulLpTwo_smul_right A φ }
  exact (T.mkContinuous (‖lctConvConst (paramB A)‖ * ‖φ.toBCF‖)
    (norm_chirpMulLpTwo_le A φ)).continuous

/-- Chirped scalar action of `C0L2With A hb` on $L^2(\mathbb{R})$. -/
scoped instance instSMulC0L2WithLpTwo {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {hb : paramB A ≠ 0} :
    SMul (C0L2With A hb) (Lp ℂ 2 (volume : Measure ℝ)) where
  smul φ g := chirpMulLpTwo A φ.toC0L2.toZeroAtInfty g

scoped instance instIsSemigroupActionC0L2WithLpTwo {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {hb : paramB A ≠ 0} :
    IsSemigroupAction (C0L2With A hb) (Lp ℂ 2 (volume : Measure ℝ)) where
  smul_zero φ := chirpMulLpTwo_zero A φ.toC0L2.toZeroAtInfty
  smul_add φ g₁ g₂ := chirpMulLpTwo_add_right A φ.toC0L2.toZeroAtInfty g₁ g₂
  mul_smul φ ψ g := by
    apply Lp.ext
    filter_upwards [coeFn_chirpMulLpTwo A (φ * ψ).toC0L2.toZeroAtInfty g,
      coeFn_chirpMulLpTwo A φ.toC0L2.toZeroAtInfty
        (chirpMulLpTwo A ψ.toC0L2.toZeroAtInfty g),
      coeFn_chirpMulLpTwo A ψ.toC0L2.toZeroAtInfty g] with u h1 h2 h3
    change (chirpMulLpTwo A (φ * ψ).toC0L2.toZeroAtInfty g : ℝ → ℂ) u =
      (chirpMulLpTwo A φ.toC0L2.toZeroAtInfty
        (chirpMulLpTwo A ψ.toC0L2.toZeroAtInfty g) : ℝ → ℂ) u
    rw [h1, h2, h3, C0L2With.coe_mul]
    ring

scoped instance instSMulCommClassC0L2WithLpTwo {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {hb : paramB A ≠ 0} :
    SMulCommClass ℂ (C0L2With A hb) (Lp ℂ 2 (volume : Measure ℝ)) where
  smul_comm c φ g := (chirpMulLpTwo_smul_right A φ.toC0L2.toZeroAtInfty c g).symm

/-- Non-unital ring homomorphism $L^1 \cap L^2 \to C_0 \cap L^2$ induced by $\mathcal{L}_A$ and
Theorem 1.1. -/
def lctC0L2Mul (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0) :
    L12With A hb →ₙ* C0L2With A hb where
  toFun f := ⟨lctC0L2 A hb f.toL12⟩
  map_mul' f g := by
    ext u
    simp only [C0L2With.coe_mul, L12With.toL12_mul, lctC0L2_apply]
    rw [lctFun_congr_ae hb (L12.coeFn_lctConv A f.toL12 g.toL12) u,
      lctFun_lctConvFun hb f.toL12.integrable g.toL12.integrable u]

theorem lctC0L2Mul_apply {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (f : L12With A hb) :
    lctC0L2Mul A hb f = ⟨lctC0L2 A hb f.toL12⟩ := by rfl

theorem toC0L2_lctC0L2Mul {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (f : L12With A hb) :
    (lctC0L2Mul A hb f).toC0L2 = lctC0L2 A hb f.toL12 := by rfl

@[simp]
theorem coe_lctC0L2Mul {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (f : L12With A hb) (u : ℝ) :
    (lctC0L2Mul A hb f : ℝ → ℂ) u = lctFun A f.toL12 u :=
  lctC0L2_apply f.toL12 u

/-- The range delta-sequence family $\bigtriangledown_0 = \{\mathcal{L}_A(\delta_n) :
\{\delta_n\} \in \bigtriangledown\}$ (line 127). -/
def deltaRangeSeqSet (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0) :
    Set (ℕ → C0L2With A hb) :=
  {ψ | ∃ δ ∈ deltaSeqSet A, ψ = fun n ↦ ⟨lctC0L2 A hb (δ n)⟩}

@[simp]
theorem mem_deltaRangeSeqSet_iff {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    {ψ : ℕ → C0L2With A hb} :
    ψ ∈ deltaRangeSeqSet A hb ↔ ∃ δ ∈ deltaSeqSet A, ψ = fun n ↦ ⟨lctC0L2 A hb (δ n)⟩ :=
  Iff.rfl

/-- Repaired Lemma 3.5 (lines 135–136): if $f_n \to g$ in $L^2(\mathbb{R})$ and
$\{\varphi_n\} \in \bigtriangledown_0$, then $\varphi_n \odot_A f_n \to g$ in $L^2(\mathbb{R})$. -/
theorem tendsto_chirpMulLpTwo_deltaRange {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) {ψ : ℕ → C0L2With A hb} (hψ : ψ ∈ deltaRangeSeqSet A hb)
    {f : ℕ → Lp ℂ 2 (volume : Measure ℝ)} {g : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n ↦ ψ n • f n) atTop (𝓝 g) := by
  rw [mem_deltaRangeSeqSet_iff] at hψ
  rcases hψ with ⟨δ, hδ, rfl⟩
  rw [mem_deltaSeqSet_iff] at hδ
  obtain ⟨M, hM_one, hM⟩ := hδ.exists_nonneg_l1_bound
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_one
  let ψ' : ℕ → C0L2With A hb := fun n ↦ ⟨lctC0L2 A hb (δ n)⟩
  have hconst : Tendsto (fun n ↦ ψ' n • g) atTop (𝓝 g) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let Cnn : NNReal := ⟨M + 1, by linarith⟩
    have hlim_enorm : Tendsto (fun n ↦
        eLpNorm ((fun u ↦ (lctChi A u * lctFun A (δ n) u) * (g : ℝ → ℂ) u) - (g : ℝ → ℂ))
          2 volume) atTop (𝓝 0) := by
      refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto
        (bound := (g : ℝ → ℂ)) (C := Cnn) ENNReal.ofNat_ne_top
        (.of_forall fun n ↦ ?_) (Lp.memLp g) (.of_forall fun n ↦ .of_forall fun u ↦ ?_)
        (.of_forall fun u ↦ ?_)
      · exact ((continuous_lctChi A).aestronglyMeasurable.mul
          (continuous_lctFun hb (δ n).integrable).aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable g)
      · rw [← sub_one_mul, eNorm_mul]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        have hle : ‖lctChi A u * lctFun A (δ n) u - 1‖ ≤ (Cnn : ℝ) := by
          calc
            ‖lctChi A u * lctFun A (δ n) u - 1‖
              ≤ ‖lctChi A u * lctFun A (δ n) u‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ ≤ (∫ t : ℝ, ‖δ n t‖) + 1 := add_le_add (norm_lctChi_mul_lctFun_le hb _ u) (by simp)
            _ ≤ M + 1 := add_le_add (hM n) le_rfl
        rw [← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal hle).trans ENNReal.ofReal_coe_nnreal.le
      · simpa only [one_mul] using
          (tendsto_lctChi_mul_lctFun_deltaSeq hb hδ u).mul_const ((g : ℝ → ℂ) u)
    have hnorm_eq : (fun n ↦ ‖ψ' n • g - g‖) =
        ENNReal.toReal ∘ fun n ↦
          eLpNorm ((fun u ↦ (lctChi A u * lctFun A (δ n) u) * (g : ℝ → ℂ) u) - (g : ℝ → ℂ))
            2 volume := by
      funext n
      rw [Function.comp_apply, Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (ψ' n • g) g,
        coeFn_chirpMulLpTwo A (lctC0L2 A hb (δ n)).toZeroAtInfty g] with u hsub h1
      rw [hsub, Pi.sub_apply, Pi.sub_apply]
      have h1' : ((ψ' n • g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) u =
          lctChi A u * lctFun A (δ n) u * (g : ℝ → ℂ) u := by
        change (chirpMulLpTwo A (lctC0L2 A hb (δ n)).toZeroAtInfty g : ℝ → ℂ) u = _
        rw [h1, lctC0L2_apply]
      rw [h1']
    rw [hnorm_eq]
    simpa only [ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim_enorm
  rw [Metric.tendsto_nhds] at hf hconst ⊢
  intro ε hε
  filter_upwards [hf (ε / (2 * M)) (by positivity), hconst (ε / 2) (by positivity)]
    with n hfn hcn
  rw [dist_eq_norm] at hfn hcn ⊢
  have hsplit : ψ' n • f n - g = ψ' n • (f n - g) + (ψ' n • g - g) := by
    rw [smul_sub_of_semigroup]
    abel
  have hbnd_n : ‖ψ' n • (f n - g)‖ ≤ M * ‖f n - g‖ := by
    refine norm_chirpMulLpTwo_le_of_bound hM_pos.le (fun u ↦ ?_) (f n - g)
    change ‖lctChi A u * lctC0L2 A hb (δ n) u‖ ≤ M
    rw [lctC0L2_apply]
    exact (norm_lctChi_mul_lctFun_le hb _ u).trans (hM n)
  have htri : ‖ψ' n • f n - g‖ ≤ M * ‖f n - g‖ + ‖ψ' n • g - g‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hbnd_n le_rfl)
  have h1 : M * ‖f n - g‖ < ε / 2 := by
    calc
      M * ‖f n - g‖ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hfn hM_pos
      _ = ε / 2 := by field_simp [hM_pos.ne']
  linarith

/-- Repaired Lemma 3.6 (lines 137–140): $\bigtriangledown_0$ is closed under the chirped product
$\odot_A$. -/
theorem deltaRangeSeqSet_mul_mem {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    {φ ψ : ℕ → C0L2With A hb} (hφ : φ ∈ deltaRangeSeqSet A hb) (hψ : ψ ∈ deltaRangeSeqSet A hb) :
    (fun n ↦ φ n * ψ n) ∈ deltaRangeSeqSet A hb := by
  rw [mem_deltaRangeSeqSet_iff] at hφ hψ ⊢
  rcases hφ with ⟨δ₁, hδ₁, rfl⟩
  rcases hψ with ⟨δ₂, hδ₂, rfl⟩
  rw [mem_deltaSeqSet_iff] at hδ₁ hδ₂
  refine ⟨fun n ↦ L12.lctConv A (δ₁ n) (δ₂ n), mem_deltaSeqSet_iff.mpr (hδ₁.lctConv hδ₂), ?_⟩
  funext n
  exact ((lctC0L2Mul A hb).map_mul ⟨δ₁ n⟩ ⟨δ₂ n⟩).symm

theorem deltaRangeSeqSet_cancel {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    {ψ : ℕ → C0L2With A hb} (hψ : ψ ∈ deltaRangeSeqSet A hb)
    {g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ)} (h : ∀ n : ℕ, ψ n • g₁ = ψ n • g₂) : g₁ = g₂ := by
  have hlim₁ : Tendsto (fun n ↦ ψ n • g₁) atTop (𝓝 g₁) :=
    tendsto_chirpMulLpTwo_deltaRange hb hψ tendsto_const_nhds
  have hlim₂ : Tendsto (fun n ↦ ψ n • g₂) atTop (𝓝 g₂) :=
    tendsto_chirpMulLpTwo_deltaRange hb hψ tendsto_const_nhds
  rw [show (fun n ↦ ψ n • g₁) = (fun n ↦ ψ n • g₂) from funext h] at hlim₁
  exact tendsto_nhds_unique hlim₁ hlim₂

scoped instance instIsDeltaFamilyLpTwo {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {hb : paramB A ≠ 0} :
    IsDeltaFamily (Lp ℂ 2 (volume : Measure ℝ)) (deltaRangeSeqSet A hb) where
  nonempty := ⟨fun n ↦ ⟨lctC0L2 A hb (smoothDeltaSeq A n)⟩,
    mem_deltaRangeSeqSet_iff.mpr ⟨smoothDeltaSeq A, smoothDeltaSeq_mem_deltaSeqSet A, rfl⟩⟩
  mul_mem hφ hψ := deltaRangeSeqSet_mul_mem hφ hψ
  cancel := fun {_} hψ {_ _} h ↦ deltaRangeSeqSet_cancel hψ h

/-- The range Boehmian space $\mathcal{B}_{\bigtriangledown} =
\mathcal{B}(L^2(\mathbb{R}), C_0(\mathbb{R}) \cap L^2(\mathbb{R}), \odot_A, \bigtriangledown_0)$
(line 127). -/
abbrev BoehmianRange (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0) : Type :=
  HarmonicAnalysis.Boehmian (Lp ℂ 2 (volume : Measure ℝ)) (deltaRangeSeqSet A hb)

/-- Underlying additive homomorphism `L12With A hb →+ Lp ℂ 2 volume` used to lift $\mathcal{L}_A$
via `HarmonicAnalysis.Boehmian.map`. -/
def lctDomainAddHom (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (_hb : paramB A ≠ 0) :
    L12With A _hb →+ Lp ℂ 2 (volume : Measure ℝ) :=
  (MeasureTheory.lct1DLIE A).toLinearMap.toAddMonoidHom.comp
    (L12.toLpTwoLinearMap.toAddMonoidHom.comp L12With.toL12LinearEquiv.toLinearMap.toAddMonoidHom)

@[simp]
theorem lctDomainAddHom_apply {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (f : L12With A hb) :
    lctDomainAddHom A hb f = MeasureTheory.lct1DLIE A f.toL12.toLpTwo := by
  rw [lctDomainAddHom]
  simp only [AddMonoidHom.coe_comp, Function.comp_apply]
  change (MeasureTheory.lct1DLIE A) (L12.toLpTwoLinearMap f.toL12) = _
  rw [L12.toLpTwoLinearMap_apply]

theorem lctDomainAddHom_compat {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) (s x : L12With A hb) :
    lctDomainAddHom A hb (s • x) = (lctC0L2Mul A hb s) • lctDomainAddHom A hb x := by
  simp only [lctDomainAddHom_apply]
  apply Lp.ext
  filter_upwards [coeFn_lct1DLIE_of_l12 A (L12.lctConv A s.toL12 x.toL12),
    coeFn_chirpMulLpTwo A (lctC0L2 A hb s.toL12).toZeroAtInfty
      (MeasureTheory.lct1DLIE A x.toL12.toLpTwo),
    coeFn_lct1DLIE_of_l12 A x.toL12] with u h1 h2 h3
  change (MeasureTheory.lct1DLIE A (L12.lctConv A s.toL12 x.toL12).toLpTwo : ℝ → ℂ) u =
    (chirpMulLpTwo A (lctC0L2 A hb s.toL12).toZeroAtInfty
      (MeasureTheory.lct1DLIE A x.toL12.toLpTwo) : ℝ → ℂ) u
  rw [h1, h2, h3, lctC0L2_apply,
    lctFun_congr_ae hb (L12.coeFn_lctConv A s.toL12 x.toL12) u,
    lctFun_lctConvFun hb s.toL12.integrable x.toL12.integrable u]

theorem lctDomainAddHom_delta {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) {φ : ℕ → L12With A hb} (hφ : φ ∈ deltaSeqSetWith A hb) :
    (fun n ↦ lctC0L2Mul A hb (φ n)) ∈ deltaRangeSeqSet A hb := by
  rw [mem_deltaRangeSeqSet_iff]
  exact ⟨fun n ↦ (φ n).toL12, mem_deltaSeqSet_iff.mpr (mem_deltaSeqSetWith_iff.mp hφ), rfl⟩

/-- Definition 3.3 (lines 141–147): Linear Canonical Transform on the Boehmian space
$\mathcal{L}_A : \mathcal{B}_{\mathcal{L}^{1,2}} \to \mathcal{B}_{\bigtriangledown}$,
defined via `HarmonicAnalysis.Boehmian.map` as
$\mathcal{L}_A[f_n / \delta_n] = [\mathcal{L}_A(f_n) / \mathcal{L}_A(\delta_n)]$. -/
def lctBoehmian (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0) :
    BoehmianL12 A hb →ₗ[ℂ] BoehmianRange A hb where
  toFun := Boehmian.map (lctDomainAddHom A hb) (lctC0L2Mul A hb)
    (lctDomainAddHom_compat hb) (lctDomainAddHom_delta hb)
  map_add' := (Boehmian.map (lctDomainAddHom A hb) (lctC0L2Mul A hb)
    (lctDomainAddHom_compat hb) (lctDomainAddHom_delta hb)).map_add
  map_smul' c F := by
    refine Boehmian.map_smul (lctDomainAddHom A hb) (fun r x ↦ ?_) (lctC0L2Mul A hb)
      (lctDomainAddHom_compat hb) (lctDomainAddHom_delta hb) c F
    rw [lctDomainAddHom_apply, lctDomainAddHom_apply, L12With.toL12_smul,
      ← L12.toLpTwoLinearMap_apply, map_smul, L12.toLpTwoLinearMap_apply, map_smul]

theorem lctBoehmian_apply {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (F : BoehmianL12 A hb) :
    lctBoehmian A hb F = Boehmian.map (lctDomainAddHom A hb) (lctC0L2Mul A hb)
      (lctDomainAddHom_compat hb) (lctDomainAddHom_delta hb) F := by rfl

theorem lctBoehmian_mk {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (p : BoehmianPair (L12With A hb) (deltaSeqSetWith A hb)) :
    lctBoehmian A hb (Boehmian.mk p) = Boehmian.mk
      ⟨fun n ↦ MeasureTheory.lct1DLIE A (p.num n).toL12.toLpTwo,
        fun n ↦ lctC0L2Mul A hb (p.den n),
        lctDomainAddHom_delta hb p.den_mem,
        fun m n ↦ by
          have hc := lctDomainAddHom_compat hb (p.den n) (p.num m)
          have hc' := lctDomainAddHom_compat hb (p.den m) (p.num n)
          simp only [lctDomainAddHom_apply] at hc hc'
          rw [← hc, p.compat m n, hc']⟩ := by
  rw [lctBoehmian_apply, Boehmian.map_mk]
  exact congrArg Boehmian.mk
    (BoehmianPair.ext (funext fun n ↦ lctDomainAddHom_apply (p.num n)) rfl)

theorem lctBoehmian_embed {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (f : L12) :
    lctBoehmian A hb (embedL12 A hb f) =
      Boehmian.embed (MeasureTheory.lct1DLIE A f.toLpTwo) := by
  rw [embedL12_apply, lctBoehmian_apply,
    Boehmian.map_embed (lctDomainAddHom A hb) (lctC0L2Mul A hb)
      (lctDomainAddHom_compat hb) (lctDomainAddHom_delta hb) (L12With.ofL12 f),
    lctDomainAddHom_apply, L12With.toL12_ofL12]

theorem lctBoehmian_action {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (s : L12With A hb) (F : BoehmianL12 A hb) :
    lctBoehmian A hb (s • F) = lctC0L2Mul A hb s • lctBoehmian A hb F := by
  rw [lctBoehmian_apply, lctBoehmian_apply]
  exact Boehmian.map_action (lctDomainAddHom A hb) (lctC0L2Mul A hb)
    (lctDomainAddHom_compat hb) (lctDomainAddHom_delta hb) s F

/-- Theorem 3.2 (injectivity part, lines 163–165):
`lctBoehmian A hb : BoehmianL12 A hb →ₗ[ℂ] BoehmianRange A hb` is injective. -/
theorem lctBoehmian_injective (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0) :
    Function.Injective (lctBoehmian A hb) := by
  intro x y hxy
  rw [lctBoehmian_apply, lctBoehmian_apply] at hxy
  refine Boehmian.map_injective (lctDomainAddHom A hb) ?_ (lctC0L2Mul A hb)
    (lctDomainAddHom_compat hb) (lctDomainAddHom_delta hb) hxy
  intro a b hab
  simp only [lctDomainAddHom_apply, ← L12.toLpTwoLinearMap_apply] at hab
  exact L12With.ext (L12.toLpTwoLinearMap_injective ((MeasureTheory.lct1DLIE A).injective hab))

/-- Extension of Theorem 1.1 to $L^1 \times L^2$: for $f \in \mathcal{L}^{1,2}(\mathbb{R})$ and
$g \in L^2(\mathbb{R})$, $\mathcal{L}_A(f *^A g) = \mathcal{L}_A(f) \odot_A \mathcal{L}_A(g)$. -/
theorem lct1DLIE_lctConvLpTwo {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    (f : L12) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    MeasureTheory.lct1DLIE A (lctConvLpTwo A f g) =
      chirpMulLpTwo A (lctZeroAtInfty hb f.integrable) (MeasureTheory.lct1DLIE A g) := by
  let convLin : Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    { toFun := lctConvLpTwo A f
      map_add' := lctConvLpTwo_add_right A f
      map_smul' := lctConvLpTwo_smul_right A f }
  let convCont : Continuous (fun x : Lp ℂ 2 (volume : Measure ℝ) ↦ lctConvLpTwo A f x) :=
    (convLin.mkContinuous ‖f.toLpOne‖ (norm_lctConvLpTwo_le A f)).continuous
  let lhsCont : Continuous (fun x : Lp ℂ 2 (volume : Measure ℝ) ↦
      MeasureTheory.lct1DLIE A (lctConvLpTwo A f x)) :=
    (MeasureTheory.lct1DLIE A).continuous.comp convCont
  let rhsCont : Continuous (fun x : Lp ℂ 2 (volume : Measure ℝ) ↦
      chirpMulLpTwo A (lctZeroAtInfty hb f.integrable) (MeasureTheory.lct1DLIE A x)) :=
    (continuous_chirpMulLpTwo A (lctZeroAtInfty hb f.integrable)).comp
      (MeasureTheory.lct1DLIE A).continuous
  have hdense :
      DenseRange (SchwartzMap.toLpCLM (𝕜 := ℂ) (E := ℝ) (F := ℂ) 2 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have heq : (fun x : Lp ℂ 2 (volume : Measure ℝ) ↦
      MeasureTheory.lct1DLIE A (lctConvLpTwo A f x)) =
      fun x : Lp ℂ 2 (volume : Measure ℝ) ↦
        chirpMulLpTwo A (lctZeroAtInfty hb f.integrable) (MeasureTheory.lct1DLIE A x) := by
    refine hdense.equalizer lhsCont rhsCont ?_
    ext φ : 1
    change MeasureTheory.lct1DLIE A (lctConvLpTwo A f (φ.toLp 2 volume)) =
      chirpMulLpTwo A (lctZeroAtInfty hb f.integrable)
        (MeasureTheory.lct1DLIE A (φ.toLp 2 volume))
    rw [← L12.toLpTwo_ofSchwartz φ, lctConvLpTwo_toLpTwo]
    have hc := lctDomainAddHom_compat hb ⟨f⟩ ⟨L12.ofSchwartz φ⟩
    simp only [lctDomainAddHom_apply, smul_eq_mul, L12With.toL12_mul] at hc
    exact hc
  exact congrFun heq g

/-! ### Lemma 3.7 (`\label{2.3.7}`) and Definition 3.4: Continuous LCT limit (lines 148–159) -/

/-- Pointwise limit of $\mathcal{L}_A(f_n)(u)$ for a representative pair `p = [f_n / φ_n]`. -/
def pairLctLimitVal {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {hb : paramB A ≠ 0} (p : BoehmianPair (L12With A hb) (deltaSeqSetWith A hb)) (u : ℝ) : ℂ :=
  limUnder atTop (fun n ↦ lctFun A (p.num n).toL12 u)

private theorem pairLct_compat_pointwise {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {hb : paramB A ≠ 0} (p : BoehmianPair (L12With A hb) (deltaSeqSetWith A hb))
    (m n : ℕ) (u : ℝ) :
    (lctChi A u * lctFun A (p.den n).toL12 u) * lctFun A (p.num m).toL12 u =
      (lctChi A u * lctFun A (p.den m).toL12 u) * lctFun A (p.num n).toL12 u := by
  have hc := congrArg L12With.toL12 (p.compat m n)
  change L12.lctConv A (p.den n).toL12 (p.num m).toL12 =
    L12.lctConv A (p.den m).toL12 (p.num n).toL12 at hc
  have h1 : lctFun A (L12.lctConv A (p.den n).toL12 (p.num m).toL12) u =
      lctFun A (L12.lctConv A (p.den m).toL12 (p.num n).toL12) u := by
    rw [hc]
  rw [lctFun_congr_ae hb (L12.coeFn_lctConv A (p.den n).toL12 (p.num m).toL12) u,
    lctFun_congr_ae hb (L12.coeFn_lctConv A (p.den m).toL12 (p.num n).toL12) u,
    lctFun_lctConvFun hb (p.den n).toL12.integrable (p.num m).toL12.integrable u,
    lctFun_lctConvFun hb (p.den m).toL12.integrable (p.num n).toL12.integrable u] at h1
  simpa only [mul_assoc] using h1

private theorem pairLct_equiv_pointwise {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {hb : paramB A ≠ 0} {p q : BoehmianPair (L12With A hb) (deltaSeqSetWith A hb)}
    (hpq : p.Equiv q) (m n : ℕ) (u : ℝ) :
    (lctChi A u * lctFun A (q.den n).toL12 u) * lctFun A (p.num m).toL12 u =
      (lctChi A u * lctFun A (p.den m).toL12 u) * lctFun A (q.num n).toL12 u := by
  have hc := congrArg L12With.toL12 (hpq m n)
  change L12.lctConv A (q.den n).toL12 (p.num m).toL12 =
    L12.lctConv A (p.den m).toL12 (q.num n).toL12 at hc
  have h1 : lctFun A (L12.lctConv A (q.den n).toL12 (p.num m).toL12) u =
      lctFun A (L12.lctConv A (p.den m).toL12 (q.num n).toL12) u := by
    rw [hc]
  rw [lctFun_congr_ae hb (L12.coeFn_lctConv A (q.den n).toL12 (p.num m).toL12) u,
    lctFun_congr_ae hb (L12.coeFn_lctConv A (p.den m).toL12 (q.num n).toL12) u,
    lctFun_lctConvFun hb (q.den n).toL12.integrable (p.num m).toL12.integrable u,
    lctFun_lctConvFun hb (p.den m).toL12.integrable (q.num n).toL12.integrable u] at h1
  simpa only [mul_assoc] using h1

private theorem pairLct_tendsto_at {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {hb : paramB A ≠ 0} (p : BoehmianPair (L12With A hb) (deltaSeqSetWith A hb)) (u : ℝ) :
    ∃ l : ℂ, Tendsto (fun n ↦ lctFun A (p.num n).toL12 u) atTop (𝓝 l) := by
  have hlim : Tendsto (fun k ↦ lctChi A u * lctFun A (p.den k).toL12 u) atTop (𝓝 1) :=
    tendsto_lctChi_mul_lctFun_deltaSeq hb (mem_deltaSeqSetWith_iff.mp p.den_mem) u
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp hlim (1 / 2) (by norm_num)).exists)
  have hne : lctChi A u * lctFun A (p.den k).toL12 u ≠ 0 := by
    intro h0
    rw [h0, dist_zero_left, norm_one] at hk
    linarith
  refine ⟨lctFun A (p.num k).toL12 u / (lctChi A u * lctFun A (p.den k).toL12 u), ?_⟩
  have hratio : (fun n ↦ lctFun A (p.num n).toL12 u) = fun n ↦
      (lctChi A u * lctFun A (p.den n).toL12 u) *
        (lctFun A (p.num k).toL12 u / (lctChi A u * lctFun A (p.den k).toL12 u)) := by
    funext n
    have hcomp := pairLct_compat_pointwise p n k u
    calc
      lctFun A (p.num n).toL12 u
        = ((lctChi A u * lctFun A (p.den k).toL12 u) * lctFun A (p.num n).toL12 u) /
            (lctChi A u * lctFun A (p.den k).toL12 u) := by
            rw [mul_div_cancel_left₀ _ hne]
      _ = ((lctChi A u * lctFun A (p.den n).toL12 u) * lctFun A (p.num k).toL12 u) /
            (lctChi A u * lctFun A (p.den k).toL12 u) := by rw [hcomp]
      _ = (lctChi A u * lctFun A (p.den n).toL12 u) *
            (lctFun A (p.num k).toL12 u / (lctChi A u * lctFun A (p.den k).toL12 u)) := by
            ring
  rw [hratio]
  simpa only [one_mul] using hlim.mul_const _

private theorem pairLct_chi_mul_limit {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {hb : paramB A ≠ 0} (p : BoehmianPair (L12With A hb) (deltaSeqSetWith A hb))
    (k : ℕ) (u : ℝ) :
    (lctChi A u * lctFun A (p.den k).toL12 u) * pairLctLimitVal p u =
      lctFun A (p.num k).toL12 u := by
  obtain ⟨l, hl⟩ := pairLct_tendsto_at p u
  have heq : pairLctLimitVal p u = l := hl.limUnder_eq
  rw [heq]
  have h1 : Tendsto (fun n ↦
      (lctChi A u * lctFun A (p.den k).toL12 u) * lctFun A (p.num n).toL12 u) atTop
      (𝓝 ((lctChi A u * lctFun A (p.den k).toL12 u) * l)) :=
    tendsto_const_nhds.mul hl
  have h2 : Tendsto (fun n ↦
      (lctChi A u * lctFun A (p.den n).toL12 u) * lctFun A (p.num k).toL12 u) atTop
      (𝓝 (lctFun A (p.num k).toL12 u)) := by
    simpa only [one_mul] using
      (tendsto_lctChi_mul_lctFun_deltaSeq hb (mem_deltaSeqSetWith_iff.mp p.den_mem) u).mul_const
        (lctFun A (p.num k).toL12 u)
  have hfun : (fun n ↦ (lctChi A u * lctFun A (p.den k).toL12 u) * lctFun A (p.num n).toL12 u) =
      fun n ↦ (lctChi A u * lctFun A (p.den n).toL12 u) * lctFun A (p.num k).toL12 u := by
    funext n
    exact pairLct_compat_pointwise p n k u
  rw [hfun] at h1
  exact tendsto_nhds_unique h1 h2

private theorem pairLct_limit_equiv {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {hb : paramB A ≠ 0} {p q : BoehmianPair (L12With A hb) (deltaSeqSetWith A hb)}
    (hpq : p.Equiv q) (u : ℝ) :
    pairLctLimitVal p u = pairLctLimitVal q u := by
  obtain ⟨lp, hlp⟩ := pairLct_tendsto_at p u
  obtain ⟨lq, hlq⟩ := pairLct_tendsto_at q u
  have hp_eq : pairLctLimitVal p u = lp := hlp.limUnder_eq
  have hq_eq : pairLctLimitVal q u = lq := hlq.limUnder_eq
  rw [hp_eq, hq_eq]
  have hlim_q : Tendsto (fun k ↦ lctChi A u * lctFun A (q.den k).toL12 u) atTop (𝓝 1) :=
    tendsto_lctChi_mul_lctFun_deltaSeq hb (mem_deltaSeqSetWith_iff.mp q.den_mem) u
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp hlim_q (1 / 2) (by norm_num)).exists)
  have hne : lctChi A u * lctFun A (q.den k).toL12 u ≠ 0 := by
    intro h0
    rw [h0, dist_zero_left, norm_one] at hk
    linarith
  have h1 : Tendsto (fun n ↦
      (lctChi A u * lctFun A (q.den k).toL12 u) * lctFun A (p.num n).toL12 u) atTop
      (𝓝 ((lctChi A u * lctFun A (q.den k).toL12 u) * lp)) :=
    tendsto_const_nhds.mul hlp
  have h2 : Tendsto (fun n ↦
      (lctChi A u * lctFun A (p.den n).toL12 u) * lctFun A (q.num k).toL12 u) atTop
      (𝓝 (lctFun A (q.num k).toL12 u)) := by
    simpa only [one_mul] using
      (tendsto_lctChi_mul_lctFun_deltaSeq hb (mem_deltaSeqSetWith_iff.mp p.den_mem) u).mul_const
        (lctFun A (q.num k).toL12 u)
  have hfun : (fun n ↦ (lctChi A u * lctFun A (q.den k).toL12 u) * lctFun A (p.num n).toL12 u) =
      fun n ↦ (lctChi A u * lctFun A (p.den n).toL12 u) * lctFun A (q.num k).toL12 u := by
    funext n
    exact pairLct_equiv_pointwise hpq n k u
  rw [hfun] at h1
  have hqk : (lctChi A u * lctFun A (q.den k).toL12 u) * lp = lctFun A (q.num k).toL12 u :=
    tendsto_nhds_unique h1 h2
  have hqk2 := pairLct_chi_mul_limit q k u
  rw [hq_eq] at hqk2
  exact mul_left_cancel₀ hne (hqk.trans hqk2.symm)

private theorem tendstoUniformlyOn_pairLctLimitVal {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) (p : BoehmianPair (L12With A hb) (deltaSeqSetWith A hb))
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n u ↦ lctFun A (p.num n).toL12 u) (pairLctLimitVal p) atTop K := by
  have hlim_unif : TendstoUniformlyOn (fun k u ↦ lctChi A u * lctFun A (p.den k).toL12 u)
      (fun _ ↦ (1 : ℂ)) atTop K :=
    tendstoUniformlyOn_lctChi_mul_lctFun_deltaSeq hb (mem_deltaSeqSetWith_iff.mp p.den_mem) hK
  obtain ⟨k, hk⟩ := ((Metric.tendstoUniformlyOn_iff.mp hlim_unif (1 / 2) (by norm_num)).exists)
  let B : ℝ := 2 * (‖MeasureTheory.lctNormConst (paramB A)‖ * ∫ t : ℝ, ‖(p.num k).toL12 t‖) + 1
  have hB : 0 < B := by positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim_unif (ε / B) (div_pos hε hB)]
    with n hn u hu
  have hden_ge : (1 / 2 : ℝ) ≤ ‖lctChi A u * lctFun A (p.den k).toL12 u‖ := by
    have hdk := hk u hu
    rw [dist_eq_norm] at hdk
    have htri : ‖(1 : ℂ)‖ - ‖lctChi A u * lctFun A (p.den k).toL12 u‖ ≤
        ‖1 - lctChi A u * lctFun A (p.den k).toL12 u‖ := norm_sub_norm_le _ _
    rw [norm_one] at htri
    linarith
  have hden_ne : lctChi A u * lctFun A (p.den k).toL12 u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hden_ge
    norm_num at hden_ge
  have heq_sub : pairLctLimitVal p u - lctFun A (p.num n).toL12 u =
      (1 - lctChi A u * lctFun A (p.den n).toL12 u) *
        (lctFun A (p.num k).toL12 u / (lctChi A u * lctFun A (p.den k).toL12 u)) := by
    have hcomp := pairLct_compat_pointwise p n k u
    have hlim_k := pairLct_chi_mul_limit p k u
    have hlim_eq : pairLctLimitVal p u =
        lctFun A (p.num k).toL12 u / (lctChi A u * lctFun A (p.den k).toL12 u) :=
      eq_div_of_mul_eq hden_ne (by rw [mul_comm]; exact hlim_k)
    have hn_eq : lctFun A (p.num n).toL12 u = (lctChi A u * lctFun A (p.den n).toL12 u) *
        (lctFun A (p.num k).toL12 u / (lctChi A u * lctFun A (p.den k).toL12 u)) := by
      calc
        lctFun A (p.num n).toL12 u
          = ((lctChi A u * lctFun A (p.den k).toL12 u) * lctFun A (p.num n).toL12 u) /
              (lctChi A u * lctFun A (p.den k).toL12 u) := by
              rw [mul_div_cancel_left₀ _ hden_ne]
        _ = ((lctChi A u * lctFun A (p.den n).toL12 u) * lctFun A (p.num k).toL12 u) /
              (lctChi A u * lctFun A (p.den k).toL12 u) := by rw [hcomp]
        _ = (lctChi A u * lctFun A (p.den n).toL12 u) *
              (lctFun A (p.num k).toL12 u / (lctChi A u * lctFun A (p.den k).toL12 u)) := by
              ring
    rw [hlim_eq, hn_eq]
    ring
  have hfk_bnd : ‖lctFun A (p.num k).toL12 u / (lctChi A u * lctFun A (p.den k).toL12 u)‖ ≤ B := by
    rw [norm_div]
    have hnum := norm_lctFun_le_integral_norm hb ((p.num k).toL12 : ℝ → ℂ) u
    have hdiv : ‖lctFun A (p.num k).toL12 u‖ / ‖lctChi A u * lctFun A (p.den k).toL12 u‖ ≤
        (‖MeasureTheory.lctNormConst (paramB A)‖ * ∫ t : ℝ, ‖(p.num k).toL12 t‖) / (1 / 2) :=
      div_le_div₀ (by positivity) hnum (by norm_num) hden_ge
    linarith
  rw [dist_eq_norm, heq_sub, norm_mul]
  have hnu := hn u hu
  rw [dist_eq_norm] at hnu
  calc
    ‖1 - lctChi A u * lctFun A (p.den n).toL12 u‖ *
        ‖lctFun A (p.num k).toL12 u / (lctChi A u * lctFun A (p.den k).toL12 u)‖
      ≤ ‖1 - lctChi A u * lctFun A (p.den n).toL12 u‖ * B :=
        mul_le_mul_of_nonneg_left hfk_bnd (norm_nonneg _)
    _ < (ε / B) * B := mul_lt_mul_of_pos_right hnu hB
    _ = ε := div_mul_cancel₀ ε hB.ne'

private theorem continuous_pairLctLimitVal {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {hb : paramB A ≠ 0} (p : BoehmianPair (L12With A hb) (deltaSeqSetWith A hb)) :
    Continuous (pairLctLimitVal p) := by
  rw [continuous_iff_continuousAt]
  intro u
  have hK : IsCompact (Metric.closedBall u 1) := isCompact_closedBall u 1
  have hunif := tendstoUniformlyOn_pairLctLimitVal hb p hK
  have hcontOn : ContinuousOn (pairLctLimitVal p) (Metric.closedBall u 1) :=
    hunif.continuousOn (Eventually.of_forall fun n ↦
      (continuous_lctFun hb (p.num n).toL12.integrable).continuousOn).frequently
  exact hcontOn.continuousAt (Metric.closedBall_mem_nhds u zero_lt_one)

/-- Definition 3.4 (lines 155–159): the continuous Linear Canonical Transform
$\mathcal{L}_A^{\mathrm{cont}}[F] \in C(\mathbb{R}, \mathbb{C})$ of a Boehmian
$F \in \mathcal{B}_{\mathcal{L}^{1,2}}$, defined as the locally uniform limit of
$\mathcal{L}_A(f_n)$. -/
def lctBoehmianCont (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0) :
    BoehmianL12 A hb → C(ℝ, ℂ) :=
  Quotient.lift
    (fun p ↦ ⟨pairLctLimitVal p, continuous_pairLctLimitVal p⟩)
    (fun _ _ h ↦ DFunLike.coe_injective (funext (pairLct_limit_equiv h)))

/-- Repaired Lemma 3.7 (`\label{2.3.7}`, lines 148–154): for every Boehmian pair
$[f_n / \varphi_n] \in \mathcal{B}_{\mathcal{L}^{1,2}}$, the functions $\mathcal{L}_A(f_n)$
converge uniformly on every compact subset $K \subseteq \mathbb{R}$ to
$\mathcal{L}_A^{\mathrm{cont}}([f_n / \varphi_n])$. -/
theorem tendstoUniformlyOn_lctBoehmianCont {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) (p : BoehmianPair (L12With A hb) (deltaSeqSetWith A hb))
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n u ↦ lctFun A (p.num n).toL12 u)
      (lctBoehmianCont A hb (Boehmian.mk p)) atTop K :=
  tendstoUniformlyOn_pairLctLimitVal hb p hK

theorem lctChi_mul_lctFun_mul_lctBoehmianCont {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    {hb : paramB A ≠ 0} (p : BoehmianPair (L12With A hb) (deltaSeqSetWith A hb))
    (k : ℕ) (u : ℝ) :
    (lctChi A u * lctFun A (p.den k).toL12 u) *
        lctBoehmianCont A hb (Boehmian.mk p) u =
      lctFun A (p.num k).toL12 u :=
  pairLct_chi_mul_limit p k u

theorem lctBoehmianCont_embed {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} {hb : paramB A ≠ 0}
    (f : L12) (u : ℝ) :
    lctBoehmianCont A hb (embedL12 A hb f) u = lctFun A f u := by
  let δ := Classical.choose (IsDeltaFamily.nonempty (G := L12With A hb) (Δ := deltaSeqSetWith A hb))
  have hδ : δ ∈ deltaSeqSetWith A hb :=
    Classical.choose_spec (IsDeltaFamily.nonempty (G := L12With A hb) (Δ := deltaSeqSetWith A hb))
  let p : BoehmianPair (L12With A hb) (deltaSeqSetWith A hb) :=
    ⟨fun n ↦ δ n * L12With.ofL12 f, δ, hδ,
      fun m n ↦ by simp only [smul_eq_mul]; exact (mul_left_comm _ _ _).symm⟩
  have hmk : embedL12 A hb f = Boehmian.mk p :=
    Boehmian.embed_eq_mk (L12With.ofL12 f) hδ
  rw [hmk]
  have hlim : Tendsto (fun k ↦ lctChi A u * lctFun A (p.den k).toL12 u) atTop (𝓝 1) :=
    tendsto_lctChi_mul_lctFun_deltaSeq hb (mem_deltaSeqSetWith_iff.mp p.den_mem) u
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp hlim (1 / 2) (by norm_num)).exists)
  have hne : lctChi A u * lctFun A (p.den k).toL12 u ≠ 0 := by
    intro h0
    rw [h0, dist_zero_left, norm_one] at hk
    linarith
  have heqk := lctChi_mul_lctFun_mul_lctBoehmianCont p k u
  have hconvk : lctFun A (p.num k).toL12 u =
      (lctChi A u * lctFun A (p.den k).toL12 u) * lctFun A f u := by
    change lctFun A (L12.lctConv A (δ k).toL12 f) u = _
    rw [lctFun_congr_ae hb (L12.coeFn_lctConv A (δ k).toL12 f) u,
      lctFun_lctConvFun hb (δ k).toL12.integrable f.integrable u]
  rw [hconvk] at heqk
  exact mul_left_cancel₀ hne heqk

end Papers.arxiv_1710_04864

end
