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
public import PaperLib.Analysis.LinearCanonicalTransform.OneDim
public import Papers.arxiv_1710_04864.LCT

/-!
# The Space $\mathcal{L}^{1,2}(\mathbb{R})$, Semigroup Structure, and Plancherel Unitarity

This module formalizes the function space $\mathcal{L}^{1,2}(\mathbb{R}) =
L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ and Section 2 up to Definition 2.1 (lines 63, 83–90) of
S. K. Panchal and Pravinkumar V. Dole, *"Linear Canonical Transform On Boehmian Space"*
(`arXiv:1710.04864v1`).

## Main declarations

- `Papers.arxiv_1710_04864.L12`: the space $\mathcal{L}^{1,2}(\mathbb{R}) =
  L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ equipped with its `AddCommGroup`, `Module ℂ`, and
  $L^2$-induced `NormedAddCommGroup` / `NormedSpace ℂ` structures.
- `Papers.arxiv_1710_04864.L12.lctConv`, `L12.commSemigroup`, `L12.nonUnitalCommRing`:
  chirp convolution $*^A$ on `L12` and Lemma 2.2 (lines 83–85) showing
  $(\mathcal{L}^{1,2}(\mathbb{R}), *^A)$ is a commutative semigroup (and non-unital commutative
  $\mathbb{C}$-algebra).
- `Papers.arxiv_1710_04864.lctConvLpTwo`: action of $\mathcal{L}^{1,2}(\mathbb{R})$ on
  $L^2(\mathbb{R})$ via $*^A$ (Lemma 2.1).
- `Papers.arxiv_1710_04864.coeFn_lct1DLIE_of_l12`, `plancherel_lct_tendsto`: bridge showing the
  canonical unitary operator `MeasureTheory.lct1DLIE A` on $L^2(\mathbb{R})$ agrees almost
  everywhere with `lctFun A` on `L12`, yielding the Plancherel-type Theorem 2.1 and Definition 2.1
  (lines 86–90).
-/

public section

noncomputable section

namespace Papers.arxiv_1710_04864

open MeasureTheory Complex Filter Set Topology ContinuousLinearMap
open scoped Real ENNReal FourierTransform Convolution Matrix.SpecialLinearGroup

/-! ### The space $\mathcal{L}^{1,2}(\mathbb{R}) = L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ -/

/-- The space $\mathcal{L}^{1,2}(\mathbb{R}) = L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ (line 63) of
almost-everywhere equivalence classes `val : ℝ →ₘ[volume] ℂ` belonging to both $L^1(\mathbb{R})$ and
$L^2(\mathbb{R})$. -/
structure L12 : Type where
  /-- Underlying almost-everywhere equivalence class of measurable functions. -/
  val : ℝ →ₘ[volume] ℂ
  /-- Proof that `val` is integrable ($L^1(\mathbb{R})$). -/
  integrable : Integrable val volume
  /-- Proof that `val` belongs to $L^2(\mathbb{R})$. -/
  memLp_two : MemLp val 2 volume

namespace L12

instance instCoeFun : CoeFun L12 (fun _ ↦ ℝ → ℂ) where
  coe f := f.val

@[ext]
theorem ext {f g : L12} (h : f.val = g.val) : f = g := by
  cases f; cases g; simp only [mk.injEq] at *; exact h

theorem ext_ae {f g : L12} (h : (f : ℝ → ℂ) =ᵐ[volume] (g : ℝ → ℂ)) : f = g :=
  ext (AEEqFun.ext h)

theorem memLp_one (f : L12) : MemLp (f : ℝ → ℂ) 1 volume :=
  memLp_one_iff_integrable.mpr f.integrable

/-- Projection from $\mathcal{L}^{1,2}(\mathbb{R})$ to $L^1(\mathbb{R})$. -/
def toLpOne (f : L12) : Lp ℂ 1 (volume : Measure ℝ) :=
  f.memLp_one.toLp f

/-- Projection from $\mathcal{L}^{1,2}(\mathbb{R})$ to $L^2(\mathbb{R})$. -/
def toLpTwo (f : L12) : Lp ℂ 2 (volume : Measure ℝ) :=
  f.memLp_two.toLp f

/-- Constructor building an element of `L12` from a concrete function `f : ℝ → ℂ` with
`Integrable f volume` and `MemLp f 2 volume`. -/
def ofFun (f : ℝ → ℂ) (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) : L12 where
  val := AEEqFun.mk f hf₁.aestronglyMeasurable
  integrable := hf₁.congr (AEEqFun.coeFn_mk f hf₁.aestronglyMeasurable).symm
  memLp_two := hf₂.ae_eq (AEEqFun.coeFn_mk f hf₁.aestronglyMeasurable).symm

/-- Canonical embedding of a Schwartz function `φ : 𝓢(ℝ, ℂ)` into `L12`. -/
def ofSchwartz (φ : SchwartzMap ℝ ℂ) : L12 :=
  ofFun φ φ.integrable (φ.memLp 2 volume)

theorem coeFn_ofFun (f : ℝ → ℂ) (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    (ofFun f hf₁ hf₂ : ℝ → ℂ) =ᵐ[volume] f :=
  AEEqFun.coeFn_mk f hf₁.aestronglyMeasurable

theorem coeFn_ofSchwartz (φ : SchwartzMap ℝ ℂ) :
    (ofSchwartz φ : ℝ → ℂ) =ᵐ[volume] (φ : ℝ → ℂ) :=
  coeFn_ofFun _ _ _

theorem coeFn_toLpTwo (f : L12) :
    (f.toLpTwo : ℝ → ℂ) =ᵐ[volume] (f : ℝ → ℂ) :=
  f.memLp_two.coeFn_toLp

theorem coeFn_toLpOne (f : L12) :
    (f.toLpOne : ℝ → ℂ) =ᵐ[volume] (f : ℝ → ℂ) :=
  f.memLp_one.coeFn_toLp

theorem toLpTwo_ofSchwartz (φ : SchwartzMap ℝ ℂ) :
    (ofSchwartz φ).toLpTwo = φ.toLp 2 volume := by
  apply Lp.ext
  exact (ofSchwartz φ).coeFn_toLpTwo.trans
    ((coeFn_ofSchwartz φ).trans (φ.coeFn_toLp 2 volume).symm)

instance instZero : Zero L12 where
  zero :=
    { val := (0 : ℝ →ₘ[volume] ℂ)
      integrable := (integrable_zero ℝ ℂ volume).congr
        (AEEqFun.coeFn_zero (α := ℝ) (β := ℂ) (μ := volume)).symm
      memLp_two := (MemLp.zero (μ := volume) (p := 2)).ae_eq
        (AEEqFun.coeFn_zero (α := ℝ) (β := ℂ) (μ := volume)).symm }

instance instAdd : Add L12 where
  add f g :=
    { val := f.val + g.val
      integrable := (f.integrable.add g.integrable).congr (AEEqFun.coeFn_add f.val g.val).symm
      memLp_two := (f.memLp_two.add g.memLp_two).ae_eq (AEEqFun.coeFn_add f.val g.val).symm }

instance instNeg : Neg L12 where
  neg f :=
    { val := -f.val
      integrable := f.integrable.neg.congr (AEEqFun.coeFn_neg f.val).symm
      memLp_two := f.memLp_two.neg.ae_eq (AEEqFun.coeFn_neg f.val).symm }

instance instSub : Sub L12 where
  sub f g :=
    { val := f.val - g.val
      integrable := (f.integrable.sub g.integrable).congr (AEEqFun.coeFn_sub f.val g.val).symm
      memLp_two := (f.memLp_two.sub g.memLp_two).ae_eq (AEEqFun.coeFn_sub f.val g.val).symm }

instance instSMulComplex : SMul ℂ L12 where
  smul c f :=
    { val := c • f.val
      integrable := (f.integrable.smul c).congr (AEEqFun.coeFn_smul c f.val).symm
      memLp_two := (f.memLp_two.const_smul c).ae_eq (AEEqFun.coeFn_smul c f.val).symm }

instance instAddCommGroup : AddCommGroup L12 where
  add := (· + ·)
  add_assoc f g h := ext (add_assoc f.val g.val h.val)
  zero := 0
  zero_add f := ext (by change (0 : ℝ →ₘ[volume] ℂ) + f.val = f.val; exact zero_add f.val)
  add_zero f := ext (by change f.val + (0 : ℝ →ₘ[volume] ℂ) = f.val; exact add_zero f.val)
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg f g := ext (sub_eq_add_neg f.val g.val)
  neg_add_cancel f := ext (by
    change -f.val + f.val = (0 : ℝ →ₘ[volume] ℂ)
    exact neg_add_cancel f.val)
  add_comm f g := ext (add_comm f.val g.val)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModuleComplex : Module ℂ L12 where
  smul := (· • ·)
  one_smul f := ext (one_smul ℂ f.val)
  mul_smul c d f := ext (mul_smul c d f.val)
  smul_zero c := ext (by
    apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_smul c (0 : ℝ →ₘ[volume] ℂ),
      AEEqFun.coeFn_zero (α := ℝ) (β := ℂ) (μ := volume)] with t ht hz
    change ⇑(c • (0 : ℝ →ₘ[volume] ℂ)) t = ⇑(0 : ℝ →ₘ[volume] ℂ) t
    rw [ht, Pi.smul_apply, hz, Pi.zero_apply, smul_zero])
  smul_add c f g := ext (smul_add c f.val g.val)
  add_smul c d f := ext (add_smul c d f.val)
  zero_smul f := ext (by
    apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_smul (0 : ℂ) f.val,
      AEEqFun.coeFn_zero (α := ℝ) (β := ℂ) (μ := volume)] with t ht hz
    change ⇑((0 : ℂ) • f.val) t = ⇑(0 : ℝ →ₘ[volume] ℂ) t
    rw [ht, Pi.smul_apply, hz, Pi.zero_apply, zero_smul])

theorem coeFn_zero : ((0 : L12) : ℝ → ℂ) =ᵐ[volume] (0 : ℝ → ℂ) := by
  change ⇑(0 : ℝ →ₘ[volume] ℂ) =ᵐ[volume] 0
  exact AEEqFun.coeFn_zero (α := ℝ) (β := ℂ) (μ := volume)

theorem coeFn_add (f g : L12) :
    ((f + g : L12) : ℝ → ℂ) =ᵐ[volume] (f : ℝ → ℂ) + (g : ℝ → ℂ) :=
  AEEqFun.coeFn_add f.val g.val

theorem coeFn_sub (f g : L12) :
    ((f - g : L12) : ℝ → ℂ) =ᵐ[volume] (f : ℝ → ℂ) - (g : ℝ → ℂ) :=
  AEEqFun.coeFn_sub f.val g.val

theorem coeFn_neg (f : L12) :
    ((-f : L12) : ℝ → ℂ) =ᵐ[volume] -(f : ℝ → ℂ) :=
  AEEqFun.coeFn_neg f.val

theorem coeFn_smul (c : ℂ) (f : L12) :
    ((c • f : L12) : ℝ → ℂ) =ᵐ[volume] c • (f : ℝ → ℂ) :=
  AEEqFun.coeFn_smul c f.val

/-- Additive linear embedding of `L12` into `Lp ℂ 2 (volume : Measure ℝ)`. -/
def toLpTwoLinearMap : L12 →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun := toLpTwo
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(f + g).coeFn_toLpTwo, Lp.coeFn_add f.toLpTwo g.toLpTwo,
      f.coeFn_toLpTwo, g.coeFn_toLpTwo, coeFn_add f g] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    exact h5
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(c • f).coeFn_toLpTwo, Lp.coeFn_smul c f.toLpTwo,
      f.coeFn_toLpTwo, coeFn_smul c f] with x h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
    exact h4

@[simp]
theorem toLpTwoLinearMap_apply (f : L12) : toLpTwoLinearMap f = f.toLpTwo := by rfl

theorem toLpTwoLinearMap_injective : Function.Injective toLpTwoLinearMap := by
  intro f g hfg
  apply ext_ae
  exact f.coeFn_toLpTwo.symm.trans ((Lp.ext_iff.mp hfg).trans g.coeFn_toLpTwo)

/-- Additive linear embedding of `L12` into `Lp ℂ 1 (volume : Measure ℝ)`. -/
def toLpOneLinearMap : L12 →ₗ[ℂ] Lp ℂ 1 (volume : Measure ℝ) where
  toFun := toLpOne
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(f + g).coeFn_toLpOne, Lp.coeFn_add f.toLpOne g.toLpOne,
      f.coeFn_toLpOne, g.coeFn_toLpOne, coeFn_add f g] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    exact h5
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(c • f).coeFn_toLpOne, Lp.coeFn_smul c f.toLpOne,
      f.coeFn_toLpOne, coeFn_smul c f] with x h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
    exact h4

@[simp]
theorem toLpOneLinearMap_apply (f : L12) : toLpOneLinearMap f = f.toLpOne := by rfl

/-- Induced $L^2(\mathbb{R})$ normed additive group structure on `L12`, so convergence in `L12`
matches $\mathcal{L}^2(\mathbb{R})$-convergence in Definitions 3.1 and 3.2. -/
instance instNormedAddCommGroup : NormedAddCommGroup L12 :=
  NormedAddCommGroup.induced L12 (Lp ℂ 2 (volume : Measure ℝ))
    toLpTwoLinearMap toLpTwoLinearMap_injective

instance instNormedSpaceComplex : NormedSpace ℂ L12 where
  norm_smul_le c f := by
    change ‖toLpTwoLinearMap (c • f)‖ ≤ ‖c‖ * ‖toLpTwoLinearMap f‖
    rw [map_smul, norm_smul]

theorem norm_eq_norm_toLpTwo (f : L12) : ‖f‖ = ‖f.toLpTwo‖ := by rfl

theorem dist_eq_dist_toLpTwo (f g : L12) : dist f g = dist f.toLpTwo g.toLpTwo := by rfl

theorem tendsto_iff_tendsto_toLpTwo {ι : Type*} {l : Filter ι} {f : ι → L12} {g : L12} :
    Tendsto f l (𝓝 g) ↔ Tendsto (fun i ↦ (f i).toLpTwo) l (𝓝 g.toLpTwo) := by
  simp only [Metric.tendsto_nhds, dist_eq_dist_toLpTwo]

theorem norm_toLpOne_eq_integral (f : L12) : ‖f.toLpOne‖ = ∫ t : ℝ, ‖f t‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae f.coeFn_toLpOne, eLpNorm_one_eq_lintegral_eNorm]
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
      f.integrable.norm.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun t ↦ (ofReal_norm (f t)).symm
  · exact f.integrable.aestronglyMeasurable

/-! ### Chirp convolution on `L12` and Lemma 2.2 (lines 83–85) -/

/-- Chirp convolution $f *^A g$ on $\mathcal{L}^{1,2}(\mathbb{R})$ (Definition 1.2, Lemma 2.1,
Lemma 2.2). -/
def lctConv (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f g : L12) : L12 :=
  ofFun (lctConvFun A f g)
    (integrable_lctConvFun A f.integrable g.integrable)
    (memLp_lctConvFun_two A f.integrable g.memLp_two)

theorem coeFn_lctConv (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f g : L12) :
    (lctConv A f g : ℝ → ℂ) =ᵐ[volume] lctConvFun A f g :=
  coeFn_ofFun _ _ _

theorem lctConv_comm (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f g : L12) :
    lctConv A f g = lctConv A g f := by
  apply ext_ae
  refine (coeFn_lctConv A f g).trans ?_
  rw [lctConvFun_comm]
  exact (coeFn_lctConv A g f).symm

theorem lctConv_zero_left (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (g : L12) :
    lctConv A 0 g = 0 := by
  apply ext_ae
  filter_upwards [coeFn_lctConv A 0 g, coeFn_zero] with t ht hz
  rw [ht, hz,
    congrFun (lctConvFun_congr_ae A coeFn_zero EventuallyEq.rfl) t,
    lctConvFun_zero_left, Pi.zero_apply]

theorem lctConv_zero_right (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f : L12) :
    lctConv A f 0 = 0 := by
  rw [lctConv_comm, lctConv_zero_left]

theorem lctConv_smul_left (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (c : ℂ) (f g : L12) :
    lctConv A (c • f) g = c • lctConv A f g := by
  apply ext_ae
  filter_upwards [coeFn_lctConv A (c • f) g, coeFn_smul c (lctConv A f g),
    coeFn_lctConv A f g] with t h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3,
    congrFun (lctConvFun_congr_ae A (coeFn_smul c f) EventuallyEq.rfl) t,
    lctConvFun_smul_left, Pi.smul_apply]

theorem lctConv_smul_right (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (c : ℂ) (f g : L12) :
    lctConv A f (c • g) = c • lctConv A f g := by
  rw [lctConv_comm, lctConv_smul_left, lctConv_comm]

theorem lctConv_add_right (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f g₁ g₂ : L12) :
    lctConv A f (g₁ + g₂) = lctConv A f g₁ + lctConv A f g₂ := by
  apply ext_ae
  filter_upwards [coeFn_lctConv A f (g₁ + g₂), coeFn_add (lctConv A f g₁) (lctConv A f g₂),
    coeFn_lctConv A f g₁, coeFn_lctConv A f g₂,
    lctConvFun_add_right A f.integrable g₁.memLp_two g₂.memLp_two] with t h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4,
    congrFun (lctConvFun_congr_ae A EventuallyEq.rfl (coeFn_add g₁ g₂)) t, h5, Pi.add_apply]

theorem lctConv_add_left (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f₁ f₂ g : L12) :
    lctConv A (f₁ + f₂) g = lctConv A f₁ g + lctConv A f₂ g := by
  rw [lctConv_comm, lctConv_add_right, lctConv_comm A g f₁, lctConv_comm A g f₂]

private theorem eq_ae_of_fourier_eq {h₁ h₂ : ℝ → ℂ}
    (h₁_int : Integrable h₁ volume) (h₁_two : MemLp h₁ 2 volume)
    (h₂_int : Integrable h₂ volume) (h₂_two : MemLp h₂ 2 volume)
    (hf : 𝓕 h₁ = 𝓕 h₂) : h₁ =ᵐ[volume] h₂ := by
  have hlp : (𝓕 (h₁_two.toLp h₁) : Lp ℂ 2 (volume : Measure ℝ)) =
      𝓕 (h₂_two.toLp h₂) := by
    apply Lp.ext
    filter_upwards [h₁_int.coeFn_fourier_toLp h₁_two, h₂_int.coeFn_fourier_toLp h₂_two]
      with ξ hξ1 hξ2
    rw [hξ1, hξ2, hf]
  have hlp_eq : h₁_two.toLp h₁ = h₂_two.toLp h₂ :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).injective hlp
  exact h₁_two.coeFn_toLp.symm.trans ((Lp.ext_iff.mp hlp_eq).trans h₂_two.coeFn_toLp)

/-- Associativity of chirp convolution on $\mathcal{L}^{1,2}(\mathbb{R})$ (Lemma 2.2):
$(f *^A g) *^A h = f *^A (g *^A h)$. -/
theorem lctConv_assoc (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f g h : L12) :
    lctConv A (lctConv A f g) h = lctConv A f (lctConv A g h) := by
  apply ext_ae
  let α : ℝ := paramA A / paramB A
  let cf : ℝ → ℂ := fun x ↦ lctChirp α x * f x
  let cg : ℝ → ℂ := fun x ↦ lctChirp α x * g x
  let ch : ℝ → ℂ := fun x ↦ lctChirp α x * h x
  have hcf_int : Integrable cf volume := integrable_chirp_mul α f.integrable
  have hcg_int : Integrable cg volume := integrable_chirp_mul α g.integrable
  have hch_int : Integrable ch volume := integrable_chirp_mul α h.integrable
  let lhs : ℝ → ℂ := fun t ↦ lctChirp α t * lctConvFun A (lctConvFun A f g) h t
  let rhs : ℝ → ℂ := fun t ↦ lctChirp α t * lctConvFun A f (lctConvFun A g h) t
  have hlhs_eq : lhs = (cf ⋆[mul ℂ ℂ, volume] cg) ⋆[mul ℂ ℂ, volume] ch := by
    ext t
    dsimp only [lhs, cf, cg, ch]
    rw [chirp_mul_lctConvFun A (lctConvFun A f g) h]
    congr 1
    exact funext fun x ↦ chirp_mul_lctConvFun A f g x
  have hrhs_eq : rhs = cf ⋆[mul ℂ ℂ, volume] (cg ⋆[mul ℂ ℂ, volume] ch) := by
    ext t
    dsimp only [rhs, cf, cg, ch]
    rw [chirp_mul_lctConvFun A f (lctConvFun A g h)]
    congr 1
    exact funext fun x ↦ chirp_mul_lctConvFun A g h x
  have hlhs_int : Integrable lhs volume :=
    integrable_chirp_mul α
      (integrable_lctConvFun A (integrable_lctConvFun A f.integrable g.integrable) h.integrable)
  have hrhs_int : Integrable rhs volume :=
    integrable_chirp_mul α
      (integrable_lctConvFun A f.integrable (integrable_lctConvFun A g.integrable h.integrable))
  have hlhs_two : MemLp lhs 2 volume :=
    memLp_chirp_mul α
      (memLp_lctConvFun_two A (integrable_lctConvFun A f.integrable g.integrable) h.memLp_two)
  have hrhs_two : MemLp rhs 2 volume :=
    memLp_chirp_mul α
      (memLp_lctConvFun_two A f.integrable (memLp_lctConvFun_two A g.integrable h.memLp_two))
  have hf_eq : 𝓕 lhs = 𝓕 rhs := by
    ext ξ
    rw [hlhs_eq, hrhs_eq,
      Real.fourier_mul_convolution_eq (hcf_int.integrable_convolution (mul ℂ ℂ) hcg_int) hch_int,
      Real.fourier_mul_convolution_eq hcf_int hcg_int,
      Real.fourier_mul_convolution_eq hcf_int (hcg_int.integrable_convolution (mul ℂ ℂ) hch_int),
      Real.fourier_mul_convolution_eq hcg_int hch_int, mul_assoc]
  have hchirp_ae : lhs =ᵐ[volume] rhs :=
    eq_ae_of_fourier_eq hlhs_int hlhs_two hrhs_int hrhs_two hf_eq
  filter_upwards [coeFn_lctConv A (lctConv A f g) h, coeFn_lctConv A f (lctConv A g h),
    hchirp_ae] with t h1 h2 ht
  rw [h1, h2,
    congrFun (lctConvFun_congr_ae A (coeFn_lctConv A f g) EventuallyEq.rfl) t,
    congrFun (lctConvFun_congr_ae A EventuallyEq.rfl (coeFn_lctConv A g h)) t]
  have hmul := congrArg (lctChirp (-α) t * ·) ht
  dsimp only [lhs, rhs] at hmul
  rwa [← mul_assoc, ← mul_assoc, lctChirp_neg_mul, one_mul, one_mul] at hmul

/-- Lemma 2.2 (lines 83–85): $(\mathcal{L}^{1,2}(\mathbb{R}), *^A)$ is a commutative semigroup. -/
@[instance_reducible]
def commSemigroup (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) : CommSemigroup L12 where
  mul := lctConv A
  mul_assoc := lctConv_assoc A
  mul_comm := lctConv_comm A

/-- $(\mathcal{L}^{1,2}(\mathbb{R}), +, *^A)$ is a non-unital commutative ring (and commutative
$\mathbb{C}$-algebra), enabling the abstract Mikusiński Boehmian construction. -/
@[instance_reducible]
def nonUnitalCommRing (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) : NonUnitalCommRing L12 where
  mul := lctConv A
  left_distrib := lctConv_add_right A
  right_distrib := lctConv_add_left A
  zero_mul := lctConv_zero_left A
  mul_zero := lctConv_zero_right A
  mul_assoc := lctConv_assoc A
  mul_comm := lctConv_comm A

/-- Norm bound `‖lctConv A f g‖ ≤ ‖f.toLpOne‖ * ‖g‖` on `L12` from Young's inequality. -/
theorem norm_lctConv_le (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f g : L12) :
    ‖lctConv A f g‖ ≤ ‖f.toLpOne‖ * ‖g‖ := by
  rw [norm_eq_norm_toLpTwo, norm_eq_norm_toLpTwo, Lp.norm_def, Lp.norm_def, Lp.norm_def,
    ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)) ?_
  calc
    eLpNorm ((lctConv A f g).toLpTwo : ℝ → ℂ) 2 volume
      = eLpNorm (lctConvFun A f g) 2 volume :=
        eLpNorm_congr_ae ((lctConv A f g).coeFn_toLpTwo.trans (coeFn_lctConv A f g))
    _ ≤ eLpNorm (f : ℝ → ℂ) 1 volume * eLpNorm (g : ℝ → ℂ) 2 volume :=
        eLpNorm_lctConvFun_le A f.integrable.aestronglyMeasurable
          g.memLp_two.aestronglyMeasurable (by norm_num)
    _ = eLpNorm (f.toLpOne : ℝ → ℂ) 1 volume * eLpNorm (g.toLpTwo : ℝ → ℂ) 2 volume := by
        rw [eLpNorm_congr_ae f.coeFn_toLpOne, eLpNorm_congr_ae g.coeFn_toLpTwo]

/-- Continuity of `g ↦ lctConv A f g` in the $L^2$-topology on `L12`. -/
theorem continuous_lctConv_right (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f : L12) :
    Continuous (fun g : L12 ↦ lctConv A f g) := by
  let L : L12 →ₗ[ℂ] L12 :=
    { toFun := lctConv A f
      map_add' := lctConv_add_right A f
      map_smul' := fun c g ↦ by simpa using lctConv_smul_right A c f g }
  exact (L.mkContinuous ‖f.toLpOne‖ (fun g ↦ norm_lctConv_le A f g)).continuous

end L12

/-! ### Action of $\mathcal{L}^{1,2}(\mathbb{R})$ on $L^2(\mathbb{R})$ and Plancherel LCT -/

/-- Chirp convolution action $f *^A g \in L^2(\mathbb{R})$ of $f \in \mathcal{L}^{1,2}(\mathbb{R})$
on $g \in L^2(\mathbb{R})$ (Lemma 2.1). -/
def lctConvLpTwo (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f : L12)
    (g : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_lctConvFun_two A f.integrable (Lp.memLp g)).toLp (lctConvFun A f g)

theorem coeFn_lctConvLpTwo (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f : L12)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (lctConvLpTwo A f g : ℝ → ℂ) =ᵐ[volume] lctConvFun A f g :=
  (memLp_lctConvFun_two A f.integrable (Lp.memLp g)).coeFn_toLp

theorem lctConvLpTwo_toLpTwo (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f g : L12) :
    lctConvLpTwo A f g.toLpTwo = (L12.lctConv A f g).toLpTwo := by
  apply Lp.ext
  filter_upwards [coeFn_lctConvLpTwo A f g.toLpTwo, (L12.lctConv A f g).coeFn_toLpTwo,
    L12.coeFn_lctConv A f g] with t h1 h2 h3
  rw [h1, h2, h3,
    congrFun (lctConvFun_congr_ae A (f := f) (f' := f) EventuallyEq.rfl g.coeFn_toLpTwo) t]

theorem norm_lctConvLpTwo_le (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f : L12)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖lctConvLpTwo A f g‖ ≤ ‖f.toLpOne‖ * ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)) ?_
  calc
    eLpNorm (lctConvLpTwo A f g) 2 volume
      = eLpNorm (lctConvFun A f g) 2 volume :=
        eLpNorm_congr_ae (coeFn_lctConvLpTwo A f g)
    _ ≤ eLpNorm (f : ℝ → ℂ) 1 volume * eLpNorm (g : ℝ → ℂ) 2 volume :=
        eLpNorm_lctConvFun_le A f.integrable.aestronglyMeasurable
          (Lp.aestronglyMeasurable g) (by norm_num)
    _ = eLpNorm (f.toLpOne : ℝ → ℂ) 1 volume * eLpNorm (g : ℝ → ℂ) 2 volume := by
        rw [eLpNorm_congr_ae f.coeFn_toLpOne]

theorem lctConvLpTwo_add_right (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f : L12)
    (g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    lctConvLpTwo A f (g₁ + g₂) = lctConvLpTwo A f g₁ + lctConvLpTwo A f g₂ := by
  apply Lp.ext
  filter_upwards [coeFn_lctConvLpTwo A f (g₁ + g₂),
    Lp.coeFn_add (lctConvLpTwo A f g₁) (lctConvLpTwo A f g₂),
    coeFn_lctConvLpTwo A f g₁, coeFn_lctConvLpTwo A f g₂,
    lctConvFun_add_right A f.integrable (Lp.memLp g₁) (Lp.memLp g₂)] with t h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4,
    congrFun (lctConvFun_congr_ae A (f := f) (f' := f) EventuallyEq.rfl (Lp.coeFn_add g₁ g₂)) t,
    h5, Pi.add_apply]

theorem lctConvLpTwo_smul_right (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f : L12) (c : ℂ)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    lctConvLpTwo A f (c • g) = c • lctConvLpTwo A f g := by
  apply Lp.ext
  filter_upwards [coeFn_lctConvLpTwo A f (c • g),
    Lp.coeFn_smul c (lctConvLpTwo A f g),
    coeFn_lctConvLpTwo A f g] with t h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3,
    congrFun (lctConvFun_congr_ae A (f := f) (f' := f) EventuallyEq.rfl (Lp.coeFn_smul c g)) t,
    lctConvFun_smul_right, Pi.smul_apply]

private theorem lct1DLIE_eq_comp_of_eq_zero {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A = 0) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    MeasureTheory.lct1DLIE A g =
      MeasureTheory.chirpMulLIE (paramC A * paramD A)
        (((((paramD A : ℝ) : ℂ) ^ (2⁻¹ : ℂ)) * ((|paramD A| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) •
          Lp.dilateLinearIsometryEquiv ℝ ℂ (paramD A) (paramD_ne_zero_of_paramB_eq_zero hb) g) := by
  have hd : paramD A ≠ 0 := paramD_ne_zero_of_paramB_eq_zero hb
  let c : ℂ := ((paramD A : ℝ) : ℂ) ^ (2⁻¹ : ℂ) * ((|paramD A| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  let U : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) := fun x ↦
    MeasureTheory.chirpMulLIE (paramC A * paramD A)
      (c • Lp.dilateLinearIsometryEquiv ℝ ℂ (paramD A) hd x)
  have hU_cont : Continuous U :=
    (MeasureTheory.chirpMulLIE (paramC A * paramD A)).continuous.comp
      ((continuous_const_smul c).comp
        (Lp.dilateLinearIsometryEquiv ℝ ℂ (paramD A) hd).continuous)
  have hU_sch : ∀ φ : SchwartzMap ℝ ℂ,
      U (φ.toLp 2 volume) = (MeasureTheory.lct1DSchwartz A φ).toLp 2 volume := by
    intro φ
    apply Lp.ext
    have hqmp : QuasiMeasurePreserving (fun u : ℝ ↦ paramD A • u) volume volume :=
      Measure.quasiMeasurePreserving_smul volume hd
    filter_upwards [MeasureTheory.coeFn_chirpMulLIE (paramC A * paramD A)
        (c • Lp.dilateLinearIsometryEquiv ℝ ℂ (paramD A) hd (φ.toLp 2 volume)),
      Lp.coeFn_smul c (Lp.dilateLinearIsometryEquiv ℝ ℂ (paramD A) hd (φ.toLp 2 volume)),
      Lp.coeFn_dilateLinearIsometryEquiv (paramD A) hd (φ.toLp 2 volume),
      hqmp.ae_eq_comp (φ.coeFn_toLp 2 volume),
      (MeasureTheory.lct1DSchwartz A φ).coeFn_toLp 2 volume] with u h1 h2 h3 h4 h5
    dsimp only [Function.comp_apply] at h4
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Complex.real_smul, h4, h5,
      MeasureTheory.lct1DSchwartz_apply_of_eq_zero hb, Module.finrank_self, Nat.cast_one]
    have habs : 0 < |paramD A| := abs_pos.mpr hd
    have hcancel : ((|paramD A| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((|paramD A| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add habs]
      norm_num
    have hexp : Complex.exp (((A 1 0 * A 1 1 * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((paramC A * paramD A * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) := by
      simp only [paramC_apply, paramD_apply]
    have hhalf : (1 / 2 : ℂ) = (2⁻¹ : ℂ) := by norm_num
    have hd_eq : A 1 1 = paramD A := rfl
    rw [hexp, hhalf, hd_eq]
    dsimp only [c]
    calc
      Complex.exp (((paramC A * paramD A * u ^ 2 / 2 : ℝ) : ℂ) * I) *
          (((paramD A : ℂ) ^ (2⁻¹ : ℂ) * ((|paramD A| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            (((|paramD A| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * φ (paramD A * u)))
        = (((paramD A : ℂ) ^ (2⁻¹ : ℂ)) *
            Complex.exp (((paramC A * paramD A * u ^ 2 / 2 : ℝ) : ℂ) * I) *
            φ (paramD A * u)) *
            (((|paramD A| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((|paramD A| ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) := by ring
      _ = ((paramD A : ℂ) ^ (2⁻¹ : ℂ)) *
            Complex.exp (((paramC A * paramD A * u ^ 2 / 2 : ℝ) : ℂ) * I) *
            φ (paramD A * u) := by rw [hcancel, mul_one]
  exact (congrFun (MeasureTheory.lct1DLIE_unique A hU_cont hU_sch) g).symm

/-- On $\mathcal{L}^{1,2}(\mathbb{R})$, the canonical unitary $L^2$ operator
`MeasureTheory.lct1DLIE A` agrees almost everywhere with the pointwise LCT formula `lctFun A`
(Theorem 2.1 and Definition 2.1, lines 86–90). -/
theorem coeFn_lct1DLIE_of_l12 (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f : L12) :
    (⇑(MeasureTheory.lct1DLIE A f.toLpTwo) : ℝ → ℂ) =ᵐ[volume] lctFun A f := by
  by_cases hb : paramB A = 0
  · rw [lct1DLIE_eq_comp_of_eq_zero hb]
    have hd : paramD A ≠ 0 := paramD_ne_zero_of_paramB_eq_zero hb
    set g₁ := Lp.dilateLinearIsometryEquiv ℝ ℂ (paramD A) hd f.toLpTwo
    set c : ℂ := ((paramD A : ℝ) : ℂ) ^ (2⁻¹ : ℂ) * ((|paramD A| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    have hqmp : QuasiMeasurePreserving (fun u : ℝ ↦ paramD A • u) volume volume :=
      Measure.quasiMeasurePreserving_smul volume hd
    filter_upwards [MeasureTheory.coeFn_chirpMulLIE (paramC A * paramD A) (c • g₁),
      Lp.coeFn_smul c g₁,
      Lp.coeFn_dilateLinearIsometryEquiv (paramD A) hd f.toLpTwo,
      hqmp.ae_eq_comp f.coeFn_toLpTwo] with u h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h4
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Complex.real_smul, h4, lctFun_of_eq_zero hb,
      Module.finrank_self, Nat.cast_one]
    have hexp : Complex.exp (((paramC A * paramD A * u ^ 2 / 2 : ℝ) : ℂ) * I) =
        lctChirp (paramC A * paramD A) u := by
      rw [lctChirp_apply]
      congr 1
      push_cast; ring
    have habs : 0 < |paramD A| := abs_pos.mpr hd
    have hcancel : ((|paramD A| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((|paramD A| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add habs]
      norm_num
    rw [hexp]
    dsimp only [c]
    calc
      lctChirp (paramC A * paramD A) u *
          (((paramD A : ℂ) ^ (2⁻¹ : ℂ) * ((|paramD A| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            (((|paramD A| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * (f : ℝ → ℂ) (paramD A * u)))
        = lctChirp (paramC A * paramD A) u * ((paramD A : ℂ) ^ (2⁻¹ : ℂ)) *
            (((|paramD A| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((|paramD A| ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) *
            (f : ℝ → ℂ) (paramD A * u) := by ring
      _ = (paramD A : ℂ) ^ (2⁻¹ : ℂ) * lctChirp (paramC A * paramD A) u *
            (f : ℝ → ℂ) (paramD A * u) := by rw [hcancel, mul_one]; ring
  · have hb' : A 0 1 ≠ 0 := hb
    rw [MeasureTheory.lct1DLIE_eq_comp_of_ne_zero hb']
    let cf : ℝ → ℂ := fun t ↦ lctChirp (paramA A / paramB A) t * f t
    have hcf_int : Integrable cf volume := integrable_chirp_mul _ f.integrable
    have hcf_two : MemLp cf 2 volume := memLp_chirp_mul _ f.memLp_two
    have hchirp_eq : MeasureTheory.chirpMulLIE (A 0 0 / A 0 1) f.toLpTwo =
        hcf_two.toLp cf := by
      apply Lp.ext
      filter_upwards [MeasureTheory.coeFn_chirpMulLIE (A 0 0 / A 0 1) f.toLpTwo,
        f.coeFn_toLpTwo, hcf_two.coeFn_toLp] with t h1 h2 h3
      rw [h1, h2, h3]
      dsimp only [cf]
      rw [lctChirp_apply]
      congr 2
      simp only [paramA_apply, paramB_apply]
      push_cast; ring
    have hg₁_eq : MeasureTheory.angularFourierLIE
        (MeasureTheory.chirpMulLIE (A 0 0 / A 0 1) f.toLpTwo) =
        Lp.bochnerPlancherelEquiv ℝ ℂ (hcf_two.toLp cf) := by
      rw [hchirp_eq, MeasureTheory.angularFourierLIE_eq_bochnerPlancherelEquiv]
    set g₁ := Lp.bochnerPlancherelEquiv ℝ ℂ (hcf_two.toLp cf)
    set g₂ := MeasureTheory.scaleLIE (A 0 1) hb' g₁
    have hg₂_eq : g₂ =
        Lp.dilateLinearIsometryEquiv ℝ ℂ (A 0 1)⁻¹ (inv_ne_zero hb') g₁ := by
      dsimp only [g₂]
      rw [MeasureTheory.scaleLIE_eq_dilateLinearIsometryEquiv]
    set g₃ := MeasureTheory.chirpMulLIE (A 1 1 / A 0 1) g₂
    have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ (A 0 1)⁻¹ • ξ) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hb')
    filter_upwards [Lp.coeFn_smul (MeasureTheory.lctPhaseFactor (A 0 1)) g₃,
      MeasureTheory.coeFn_chirpMulLIE (A 1 1 / A 0 1) g₂,
      Lp.coeFn_dilateLinearIsometryEquiv (A 0 1)⁻¹ (inv_ne_zero hb') g₁,
      hqmp.ae_eq_comp (hcf_int.coeFn_bochnerPlancherelEquiv_toLp hcf_two)] with ξ h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h4
    rw [hg₁_eq]
    change ⇑(MeasureTheory.lctPhaseFactor (A 0 1) • g₃) ξ = lctFun A f ξ
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, hg₂_eq, h3, Complex.real_smul, h4,
      lctFun_eq_fourier hb, MeasureTheory.bochnerFourier_eq_smul_fourier,
      Module.finrank_self, Nat.cast_one, Complex.real_smul, smul_eq_mul, smul_eq_mul]
    have hnorm := MeasureTheory.lctNormConst_eq (b := A 0 1) hb'
    have hexp_d : Complex.exp (((A 1 1 / A 0 1 * ξ ^ 2 / 2 : ℝ) : ℂ) * I) =
        lctChirp (paramD A / paramB A) ξ := by
      rw [lctChirp_apply]
      simp only [paramB_apply, paramD_apply]
      congr 1; push_cast; ring
    have hsqrt : (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) =
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Complex.ofReal_inv, ← Real.rpow_neg Real.two_pi_pos.le]
      congr 2; ring
    have habs_inv : |((A 0 1)⁻¹)| ^ ((1 : ℝ) / 2) = |A 0 1| ^ (-(1 / 2 : ℝ)) := by
      rw [abs_inv, Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _)]
    have harg : (2 * Real.pi)⁻¹ * ((A 0 1)⁻¹ * ξ) = ξ / (2 * Real.pi * paramB A) := by
      rw [paramB_apply]
      ring
    have hb_eq : paramB A = A 0 1 := paramB_apply A
    have hnorm' : MeasureTheory.lctNormConst (paramB A) =
        MeasureTheory.lctPhaseFactor (A 0 1) * ((|A 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ := by
      rw [hb_eq]
      exact hnorm
    rw [hexp_d, hsqrt, habs_inv, harg, hnorm']
    dsimp only [cf]
    ring

/-- Theorem 2.1 (Plancherel-type theorem, lines 86–87): if a sequence
$f_n \in \mathcal{L}^{1,2}(\mathbb{R})$ converges in $L^2(\mathbb{R})$ to
$g \in L^2(\mathbb{R})$, then $\mathcal{L}_A(f_n) \to \mathcal{L}_A(g)$ in $L^2(\mathbb{R})$. -/
theorem plancherel_lct_tendsto (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    {f : ℕ → L12} {g : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : Tendsto (fun n ↦ (f n).toLpTwo) atTop (𝓝 g)) :
    Tendsto (fun n ↦ MeasureTheory.lct1DLIE A (f n).toLpTwo) atTop
      (𝓝 (MeasureTheory.lct1DLIE A g)) :=
  ((MeasureTheory.lct1DLIE A).continuous.tendsto g).comp hf

end Papers.arxiv_1710_04864

end
