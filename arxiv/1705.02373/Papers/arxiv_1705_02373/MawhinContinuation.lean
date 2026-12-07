module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson L. A. de Araujo, Abílio Lemos,
   Alexandre Miranda Alves, Kennedy Martins Pedroso, "Some results on Ricatti Equations, Floquet
   Theory and Applications", arXiv:1705.02373v3, https://arxiv.org/abs/1705.02373v3. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Dynamics.FixedPoints.LeraySchauderIndex
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Coincidence Degree and Mawhin's Continuation Theorem

Formalization of Fredholm operators of index zero between real Banach spaces, continuous projector
and right-inverse decompositions, $L$-compactness on closures of bounded open sets, the
finite-dimensional Brouwer degree on $\ker L$, and Mawhin's continuation theorem for semilinear
operator equations $Lx = Nx$.

## Main declarations

- `Papers.arxiv_1705_02373.IsFredholmIndexZero`, `Papers.arxiv_1705_02373.kerSubmodule`,
  `Papers.arxiv_1705_02373.exists_fredholm_projectors`: Fredholm operators of index zero and
  existence of continuous projectors $P, Q$, isomorphism $J : \mathrm{Im}\,Q \simeq \ker L$, and
  pseudoinverse $K_P : \mathrm{Im}\,L \to \mathrm{Dom}\,L$.
- `Papers.arxiv_1705_02373.sub_projector_mem_range`,
  `Papers.arxiv_1705_02373.rightInvComplComp`, `Papers.arxiv_1705_02373.IsLCompactOn`:
  $L$-compactness of a nonlinear mapping $N$ on $\overline{\Omega}$.
- `Papers.arxiv_1705_02373.brouwerDegreeKer`,
  `Papers.arxiv_1705_02373.exists_zero_of_brouwerDegreeKer_ne_zero`,
  `Papers.arxiv_1705_02373.brouwerDegreeKer_homotopy`,
  `Papers.arxiv_1705_02373.brouwerDegreeKer_id_ball`,
  `Papers.arxiv_1705_02373.brouwerDegreeKer_neg_id_ball`,
  `Papers.arxiv_1705_02373.brouwerDegreeKer_neg`: finite-dimensional Brouwer degree on $\ker L$
  with zero-existence, homotopy invariance, normalization, and reflection parity.
- `Papers.arxiv_1705_02373.mawhin_continuation_theorem`: Mawhin's continuation theorem proved
  under standard Lean axioms via the Granas–Leray–Schauder fixed-point index.

## Source correspondence

Corresponds to Section 2 of `arXiv:1705.02373v3` (`main.tex`):
- Definition 2.1: `IsFredholmIndexZero`, `kerSubmodule`, `exists_fredholm_projectors`.
- Definition 2.2: `sub_projector_mem_range`, `rightInvComplComp`, `IsLCompactOn`.
- Proposition 2.3 (Mawhin's Continuation Theorem, Eq. (15)):
  `mawhin_continuation_theorem`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1705_02373

open Function Set Filter Topology
open scoped Pointwise

section FredholmAndLCompact

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {DomL : Submodule ℝ X}

/-- Embedded kernel submodule $\ker L \subseteq X$ of a linear operator
$L : \mathrm{Dom}\,L \to Y$ defined on a submodule $\mathrm{Dom}\,L \le X$. -/
def kerSubmodule (L : DomL →ₗ[ℝ] Y) : Submodule ℝ X :=
  (LinearMap.ker L).map DomL.subtype

/-- Definitional equality for `kerSubmodule`. -/
theorem kerSubmodule_def (L : DomL →ₗ[ℝ] Y) :
    kerSubmodule L = (LinearMap.ker L).map DomL.subtype := rfl

/-- Membership characterization for `kerSubmodule`. -/
@[simp, grind =]
theorem mem_kerSubmodule_iff (L : DomL →ₗ[ℝ] Y) (x : X) :
    x ∈ kerSubmodule L ↔ ∃ u : DomL, L u = 0 ∧ (u : X) = x := by
  simp [kerSubmodule]

/-- A linear operator $L : \mathrm{Dom}\,L \subseteq X \to Y$ between real Banach spaces is a
Fredholm mapping of index zero if $\mathrm{Im}\,L$ is closed in $Y$, $\ker L$ and
$Y / \mathrm{Im}\,L$ are finite-dimensional, and $\dim \ker L = \mathrm{codim}\,\mathrm{Im}\,L$. -/
def IsFredholmIndexZero (L : DomL →ₗ[ℝ] Y) : Prop :=
  IsClosed (LinearMap.range L : Set Y) ∧
    FiniteDimensional ℝ (LinearMap.ker L) ∧
    FiniteDimensional ℝ (Y ⧸ LinearMap.range L) ∧
    Module.finrank ℝ (LinearMap.ker L) = Module.finrank ℝ (Y ⧸ LinearMap.range L)

/-- Definitional equality for `IsFredholmIndexZero`. -/
theorem isFredholmIndexZero_def (L : DomL →ₗ[ℝ] Y) :
    IsFredholmIndexZero L =
      (IsClosed (LinearMap.range L : Set Y) ∧
        FiniteDimensional ℝ (LinearMap.ker L) ∧
        FiniteDimensional ℝ (Y ⧸ LinearMap.range L) ∧
        Module.finrank ℝ (LinearMap.ker L) = Module.finrank ℝ (Y ⧸ LinearMap.range L)) := rfl

/-- Characterization of `IsFredholmIndexZero`. -/
@[simp, grind =]
theorem isFredholmIndexZero_iff (L : DomL →ₗ[ℝ] Y) :
    IsFredholmIndexZero L ↔
      IsClosed (LinearMap.range L : Set Y) ∧
        FiniteDimensional ℝ (LinearMap.ker L) ∧
        FiniteDimensional ℝ (Y ⧸ LinearMap.range L) ∧
        Module.finrank ℝ (LinearMap.ker L) = Module.finrank ℝ (Y ⧸ LinearMap.range L) := Iff.rfl

/-- Closedness of $\mathrm{Im}\,L$ for a Fredholm operator of index zero. -/
theorem IsFredholmIndexZero.isClosed_range {L : DomL →ₗ[ℝ] Y}
    (hL : IsFredholmIndexZero L) : IsClosed (LinearMap.range L : Set Y) := hL.1

/-- Finite-dimensionality of $\ker L$ for a Fredholm operator of index zero. -/
theorem IsFredholmIndexZero.finiteDimensional_ker {L : DomL →ₗ[ℝ] Y}
    (hL : IsFredholmIndexZero L) : FiniteDimensional ℝ (LinearMap.ker L) := hL.2.1

/-- Finite-dimensionality of $Y / \mathrm{Im}\,L$ for a Fredholm operator of index zero. -/
theorem IsFredholmIndexZero.finiteDimensional_quotient {L : DomL →ₗ[ℝ] Y}
    (hL : IsFredholmIndexZero L) : FiniteDimensional ℝ (Y ⧸ LinearMap.range L) := hL.2.2.1

/-- Equality $\dim \ker L = \dim (Y / \mathrm{Im}\,L)$ for a Fredholm operator of index zero. -/
theorem IsFredholmIndexZero.finrank_ker_eq {L : DomL →ₗ[ℝ] Y}
    (hL : IsFredholmIndexZero L) :
    Module.finrank ℝ (LinearMap.ker L) = Module.finrank ℝ (Y ⧸ LinearMap.range L) := hL.2.2.2

/-- Finite-dimensionality of `kerSubmodule L` when `IsFredholmIndexZero L`. -/
theorem IsFredholmIndexZero.finiteDimensional_kerSubmodule {L : DomL →ₗ[ℝ] Y}
    (hL : IsFredholmIndexZero L) : FiniteDimensional ℝ (kerSubmodule L) := by
  have _ : FiniteDimensional ℝ (LinearMap.ker L) := hL.2.1
  exact ((LinearMap.ker L).equivMapOfInjective DomL.subtype Subtype.val_injective).finiteDimensional

private lemma exists_continuous_projector_of_finiteDimensional (V₀ : Submodule ℝ X)
    [FiniteDimensional ℝ V₀] :
    ∃ P : X →L[ℝ] X, P.comp P = P ∧ LinearMap.range (P : X →ₗ[ℝ] X) = V₀ := by
  let b := Module.finBasis ℝ V₀
  have hex (i : Fin (Module.finrank ℝ V₀)) :
      ∃ φ : StrongDual ℝ X, ∀ v : V₀, φ (v : X) = b.coord i v := by
    obtain ⟨φ, hφ, _⟩ := exists_extension_norm_eq V₀ (b.coord i).toContinuousLinearMap
    exact ⟨φ, fun v ↦ hφ v⟩
  choose φ hφ using hex
  let P : X →L[ℝ] X := ∑ i, (φ i).smulRight ((b i : V₀) : X)
  have hP_mem (x : X) : P x ∈ V₀ := by
    rw [sum_apply]
    exact Submodule.sum_mem V₀ fun i _ ↦ V₀.smul_mem (φ i x) (b i).2
  have hP_fix (v : V₀) : P (v : X) = (v : X) := by
    rw [sum_apply]
    simp only [ContinuousLinearMap.smulRight_apply, hφ, Module.Basis.coord_apply,
      ← Submodule.coe_smul_of_tower, ← Submodule.coe_sum]
    exact congrArg Subtype.val (b.sum_repr v)
  refine ⟨P, ?_, le_antisymm ?_ ?_⟩
  · ext x; exact hP_fix ⟨P x, hP_mem x⟩
  · rintro _ ⟨x, rfl⟩; exact hP_mem x
  · intro x hx; exact ⟨x, hP_fix ⟨x, hx⟩⟩

/-- Existence of continuous linear projectors $P, Q$, a continuous linear isomorphism
$J : \mathrm{Im}\,Q \simeq \ker L$, and a right inverse $K_P : \mathrm{Im}\,L \to \mathrm{Dom}\,L$
for any Fredholm operator $L$ of index zero. -/
theorem exists_fredholm_projectors {L : DomL →ₗ[ℝ] Y}
    (hL : IsFredholmIndexZero L) :
    ∃ (P : X →L[ℝ] X) (Q : Y →L[ℝ] Y) (_ : Q.comp Q = Q)
      (_ : LinearMap.ker (Q : Y →ₗ[ℝ] Y) = LinearMap.range L)
      (_ : LinearMap.range (Q : Y →ₗ[ℝ] Y) ≃L[ℝ] kerSubmodule L)
      (K_P : LinearMap.range L →ₗ[ℝ] DomL),
      P.comp P = P ∧
        LinearMap.range (P : X →ₗ[ℝ] X) = kerSubmodule L ∧
        (∀ y : LinearMap.range L, L (K_P y) = y.1 ∧ P (K_P y : X) = 0) ∧
        (∀ u : DomL, (K_P ⟨L u, LinearMap.mem_range_self L u⟩ : X) = (u : X) - P (u : X)) := by
  have _ : FiniteDimensional ℝ (LinearMap.ker L) := hL.2.1
  have _ : FiniteDimensional ℝ (Y ⧸ LinearMap.range L) := hL.2.2.1
  have _ : FiniteDimensional ℝ (kerSubmodule L) := hL.finiteDimensional_kerSubmodule
  obtain ⟨P, hPproj, hPrange⟩ := exists_continuous_projector_of_finiteDimensional (kerSubmodule L)
  let R : Submodule ℝ Y := LinearMap.range L
  have _ : IsClosed (R : Set Y) := hL.1
  let mkQL : Y →L[ℝ] Y ⧸ R :=
    R.mkQ.mkContinuous 1 fun y ↦ by simpa using Submodule.Quotient.norm_mk_le R y
  let bQ := Module.finBasis ℝ (Y ⧸ R)
  choose yQ hyQ using fun j ↦ Submodule.mkQ_surjective R (bQ j)
  let s : (Y ⧸ R) →ₗ[ℝ] Y := bQ.constr ℝ yQ
  have hs_sec : ∀ q : Y ⧸ R, R.mkQ (s q) = q := fun q ↦
    DFunLike.congr_fun (bQ.ext fun j ↦ by simp [s, hyQ j] : R.mkQ.comp s = LinearMap.id) q
  let Q : Y →L[ℝ] Y := s.toContinuousLinearMap.comp mkQL
  have hQproj : Q.comp Q = Q := by
    ext y; change s (R.mkQ (s (R.mkQ y))) = s (R.mkQ y); rw [hs_sec]
  have hQker : LinearMap.ker (Q : Y →ₗ[ℝ] Y) = LinearMap.range L := by
    ext y
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    refine ⟨fun h0 ↦ ?_, fun hy ↦ ?_⟩
    · have hmk : R.mkQ y = 0 := by
        rw [← hs_sec (R.mkQ y), show s (R.mkQ y) = Q y from rfl, h0, map_zero]
      exact (Submodule.Quotient.mk_eq_zero R).mp hmk
    · change s (Submodule.Quotient.mk y) = 0
      rw [(Submodule.Quotient.mk_eq_zero R).mpr hy, map_zero]
  let eQR : LinearMap.range (Q : Y →ₗ[ℝ] Y) ≃ₗ[ℝ] (Y ⧸ R) :=
    (Q : Y →ₗ[ℝ] Y).quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hQker)
  have _ : FiniteDimensional ℝ (LinearMap.range (Q : Y →ₗ[ℝ] Y)) := eQR.symm.finiteDimensional
  have hfinrank : Module.finrank ℝ (LinearMap.range (Q : Y →ₗ[ℝ] Y)) =
      Module.finrank ℝ (kerSubmodule L) :=
    eQR.finrank_eq.trans (hL.2.2.2.symm.trans
      ((LinearMap.ker L).equivMapOfInjective DomL.subtype Subtype.val_injective).finrank_eq)
  let J : LinearMap.range (Q : Y →ₗ[ℝ] Y) ≃L[ℝ] kerSubmodule L :=
    ContinuousLinearEquiv.ofFinrankEq hfinrank
  let DomP : Submodule ℝ DomL := LinearMap.ker ((P : X →ₗ[ℝ] X).comp DomL.subtype)
  let L_P : DomP →ₗ[ℝ] LinearMap.range L :=
    (L.codRestrict (LinearMap.range L) (LinearMap.mem_range_self L)).comp DomP.subtype
  have hLP_bij : Function.Bijective L_P := by
    refine ⟨(injective_iff_map_eq_zero L_P).mpr fun u hu ↦ ?_, fun y ↦ ?_⟩
    · have hmemP : (u.1 : X) ∈ LinearMap.range (P : X →ₗ[ℝ] X) := by
        rw [hPrange]; exact (mem_kerSubmodule_iff L _).mpr ⟨u.1, congrArg Subtype.val hu, rfl⟩
      rcases hmemP with ⟨x, hx⟩
      have hux0 : (u.1 : X) = 0 := by
        calc (u.1 : X) = P x := hx.symm
          _ = (P.comp P) x := by rw [hPproj]
          _ = P (u.1 : X) := congrArg P hx
          _ = 0 := u.2
      exact Subtype.ext (Subtype.ext hux0)
    · rcases y.2 with ⟨u₀, hu₀⟩
      have hPu₀ : P (u₀ : X) ∈ kerSubmodule L := by
        rw [← hPrange]; exact LinearMap.mem_range_self (P : X →ₗ[ℝ] X) (u₀ : X)
      rcases (mem_kerSubmodule_iff L _).mp hPu₀ with ⟨p₀, hLp₀, hp₀_eq⟩
      have hu₁_dom : u₀ - p₀ ∈ DomP := by
        change P ((u₀ - p₀ : DomL) : X) = 0
        rw [Submodule.coe_sub, map_sub, hp₀_eq, ← ContinuousLinearMap.comp_apply, hPproj, sub_self]
      refine ⟨⟨u₀ - p₀, hu₁_dom⟩, Subtype.ext ?_⟩
      change L (u₀ - p₀) = y.1
      rw [map_sub, hu₀, hLp₀, sub_zero]
  let eLP := LinearEquiv.ofBijective L_P hLP_bij
  let K_P : LinearMap.range L →ₗ[ℝ] DomL := DomP.subtype.comp eLP.symm.toLinearMap
  refine ⟨P, Q, hQproj, hQker, J, K_P, hPproj, hPrange,
    fun y ↦ ⟨congrArg Subtype.val (eLP.apply_symm_apply y), (eLP.symm y).2⟩, fun u ↦ ?_⟩
  have hPu : P (u : X) ∈ kerSubmodule L := by
    rw [← hPrange]; exact LinearMap.mem_range_self (P : X →ₗ[ℝ] X) (u : X)
  rcases (mem_kerSubmodule_iff L _).mp hPu with ⟨p_u, hLp_u, hp_u_eq⟩
  have hdom : u - p_u ∈ DomP := by
    change P ((u - p_u : DomL) : X) = 0
    rw [Submodule.coe_sub, map_sub, hp_u_eq, ← ContinuousLinearMap.comp_apply, hPproj, sub_self]
  have hLy : L_P ⟨u - p_u, hdom⟩ = ⟨L u, LinearMap.mem_range_self L u⟩ :=
    Subtype.ext (by change L (u - p_u) = L u; rw [map_sub, hLp_u, sub_zero])
  have hsymm : eLP.symm ⟨L u, LinearMap.mem_range_self L u⟩ = ⟨u - p_u, hdom⟩ :=
    eLP.injective ((eLP.apply_symm_apply _).trans hLy.symm)
  calc (K_P ⟨L u, LinearMap.mem_range_self L u⟩ : X)
      = ((eLP.symm ⟨L u, LinearMap.mem_range_self L u⟩ : DomP) : X) := rfl
    _ = ((u - p_u : DomL) : X) := by rw [hsymm]
    _ = (u : X) - P (u : X) := by rw [Submodule.coe_sub, hp_u_eq]

/-- For a continuous linear projector $Q : Y \to Y$ with $\ker Q = \mathrm{Im}\,L$,
$(I - Q)y$ lies in $\mathrm{Im}\,L$ for every $y \in Y$. -/
theorem sub_projector_mem_range (L : DomL →ₗ[ℝ] Y)
    {Q : Y →L[ℝ] Y} (hQproj : Q.comp Q = Q)
    (hQker : LinearMap.ker (Q : Y →ₗ[ℝ] Y) = LinearMap.range L) (y : Y) :
    y - Q y ∈ LinearMap.range L := by
  rw [← hQker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
    ← ContinuousLinearMap.comp_apply, hQproj, sub_self]

/-- The composite operator $K_P(I - Q)N : X \to X$ associated with a Fredholm operator $L$,
projector $Q$, right inverse $K_P$, and nonlinear map $N : X \to Y$. -/
def rightInvComplComp (L : DomL →ₗ[ℝ] Y)
    (Q : Y →L[ℝ] Y) (hQproj : Q.comp Q = Q)
    (hQker : LinearMap.ker (Q : Y →ₗ[ℝ] Y) = LinearMap.range L)
    (K_P : LinearMap.range L →ₗ[ℝ] DomL) (N : X → Y) (x : X) : X :=
  (K_P ⟨N x - Q (N x), sub_projector_mem_range L hQproj hQker (N x)⟩ : X)

/-- Definitional equality for `rightInvComplComp`. -/
theorem rightInvComplComp_def (L : DomL →ₗ[ℝ] Y)
    (Q : Y →L[ℝ] Y) (hQproj : Q.comp Q = Q)
    (hQker : LinearMap.ker (Q : Y →ₗ[ℝ] Y) = LinearMap.range L)
    (K_P : LinearMap.range L →ₗ[ℝ] DomL) (N : X → Y) :
    rightInvComplComp L Q hQproj hQker K_P N =
      fun x ↦ (K_P ⟨N x - Q (N x), sub_projector_mem_range L hQproj hQker (N x)⟩ : X) := rfl

/-- Pointwise evaluation of `rightInvComplComp`. -/
@[simp, grind =]
theorem rightInvComplComp_apply (L : DomL →ₗ[ℝ] Y)
    (Q : Y →L[ℝ] Y) (hQproj : Q.comp Q = Q)
    (hQker : LinearMap.ker (Q : Y →ₗ[ℝ] Y) = LinearMap.range L)
    (K_P : LinearMap.range L →ₗ[ℝ] DomL) (N : X → Y) (x : X) :
    rightInvComplComp L Q hQproj hQker K_P N x =
      (K_P ⟨N x - Q (N x), sub_projector_mem_range L hQproj hQker (N x)⟩ : X) := rfl

/-- A mapping $N : X \to Y$ is $L$-compact on $\overline{\Omega}$ if $QN(\overline{\Omega})$ is
bounded in $Y$ and $K_P(I - Q)N : \overline{\Omega} \to X$ is compact (continuous on
$\overline{\Omega}$ with compact image closure). -/
def IsLCompactOn (L : DomL →ₗ[ℝ] Y)
    (Q : Y →L[ℝ] Y) (hQproj : Q.comp Q = Q)
    (hQker : LinearMap.ker (Q : Y →ₗ[ℝ] Y) = LinearMap.range L)
    (K_P : LinearMap.range L →ₗ[ℝ] DomL) (N : X → Y) (Ω : Set X) : Prop :=
  Bornology.IsBounded (Q '' (N '' closure Ω)) ∧
    ContinuousOn (rightInvComplComp L Q hQproj hQker K_P N) (closure Ω) ∧
    IsCompact (closure (rightInvComplComp L Q hQproj hQker K_P N '' closure Ω))

/-- Definitional equality for `IsLCompactOn`. -/
theorem isLCompactOn_def (L : DomL →ₗ[ℝ] Y)
    (Q : Y →L[ℝ] Y) (hQproj : Q.comp Q = Q)
    (hQker : LinearMap.ker (Q : Y →ₗ[ℝ] Y) = LinearMap.range L)
    (K_P : LinearMap.range L →ₗ[ℝ] DomL) (N : X → Y) (Ω : Set X) :
    IsLCompactOn L Q hQproj hQker K_P N Ω =
      (Bornology.IsBounded (Q '' (N '' closure Ω)) ∧
        ContinuousOn (rightInvComplComp L Q hQproj hQker K_P N) (closure Ω) ∧
        IsCompact (closure (rightInvComplComp L Q hQproj hQker K_P N '' closure Ω))) := rfl

/-- Characterization of `IsLCompactOn`. -/
@[simp, grind =]
theorem isLCompactOn_iff (L : DomL →ₗ[ℝ] Y)
    (Q : Y →L[ℝ] Y) (hQproj : Q.comp Q = Q)
    (hQker : LinearMap.ker (Q : Y →ₗ[ℝ] Y) = LinearMap.range L)
    (K_P : LinearMap.range L →ₗ[ℝ] DomL) (N : X → Y) (Ω : Set X) :
    IsLCompactOn L Q hQproj hQker K_P N Ω ↔
      Bornology.IsBounded (Q '' (N '' closure Ω)) ∧
        ContinuousOn (rightInvComplComp L Q hQproj hQker K_P N) (closure Ω) ∧
        IsCompact (closure (rightInvComplComp L Q hQproj hQker K_P N '' closure Ω)) := Iff.rfl

end FredholmAndLCompact

section FiniteDimBrouwerDegree

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Finite-dimensional Brouwer degree $\deg(f, U, 0)$ on a finite-dimensional real normed space
$V$, defined as the finite-dimensional fixed-point index of $x \mapsto x - f(x)$ on $U$. -/
noncomputable def brouwerDegreeKer (f : V → V) (U : Set V) : ℤ :=
  Dynamics.finiteDimFixedPointIndex (fun x ↦ x - f x) U

/-- Definitional equality for `brouwerDegreeKer`. -/
theorem brouwerDegreeKer_def (f : V → V) (U : Set V) :
    brouwerDegreeKer f U = Dynamics.finiteDimFixedPointIndex (fun x ↦ x - f x) U := rfl

/-- Pointwise evaluation of `brouwerDegreeKer`. -/
@[simp, grind =]
theorem brouwerDegreeKer_apply (f : V → V) (U : Set V) :
    brouwerDegreeKer f U = Dynamics.finiteDimFixedPointIndex (fun x ↦ x - f x) U := rfl

private lemma isIterateAdmissiblePair_sub_of_ne_frontier {f : V → V} {U : Set V}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hfr : ∀ x ∈ frontier U, f x ≠ 0) :
    Dynamics.IsIterateAdmissiblePair 1 (fun x ↦ x - f x) U := by
  have hcl_comp : IsCompact (closure U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hU_bdd.closure
  have hloc : Dynamics.iterateFixedLocus 1 (fun x ↦ x - f x) U = closure U ∩ f ⁻¹' {0} := by
    ext x; simp [and_comm]
  refine ⟨hU_open, by rw [Function.iterate_one]; exact continuousOn_id.sub hf, ?_, ?_⟩
  · rw [hloc]; rintro x ⟨hx_cl, hx0⟩; by_contra hxU
    exact hfr x ⟨hx_cl, by rwa [hU_open.interior_eq]⟩ hx0
  · rw [hloc]; exact hcl_comp.of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton) inter_subset_left

/-- Existence of a zero in $U$ when `brouwerDegreeKer f U ≠ 0`. -/
theorem exists_zero_of_brouwerDegreeKer_ne_zero {f : V → V} {U : Set V}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hfr : ∀ x ∈ frontier U, f x ≠ 0)
    (hne : brouwerDegreeKer f U ≠ 0) :
    ∃ x ∈ U, f x = 0 := by
  obtain ⟨x, hxU, hfix⟩ := Dynamics.exists_fixedPoint_of_finiteDimFixedPointIndex_ne_zero
    (isIterateAdmissiblePair_sub_of_ne_frontier hU_open hU_bdd hf hfr) hne
  exact ⟨x, hxU, sub_eq_self.mp hfix⟩

/-- Homotopy invariance of `brouwerDegreeKer` along a homotopy vanishing nowhere on
$\partial U$. -/
theorem brouwerDegreeKer_homotopy {H : ℝ → V → V} {U : Set V}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hH : ContinuousOn (fun p : ℝ × V ↦ H p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ closure U))
    (hfr : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier U, H μ x ≠ 0) :
    brouwerDegreeKer (H 0) U = brouwerDegreeKer (H 1) U := by
  let G : ℝ → V → V := fun μ x ↦ x - H μ x
  have hG_cont : ContinuousOn (fun p : ℝ × V ↦ (G p.1)^[1] p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ closure U) :=
    (continuousOn_snd.sub hH).congr fun _ _ ↦ rfl
  have hcl_comp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ closure U) :=
    isCompact_Icc.prod (Metric.isCompact_of_isClosed_isBounded isClosed_closure hU_bdd.closure)
  have hloc : Dynamics.homotopyIterateFixedLocus 1 G U =
      (Set.Icc (0 : ℝ) 1 ×ˢ closure U) ∩
        (fun p : ℝ × V ↦ (G p.1)^[1] p.2 - p.2) ⁻¹' {0} := by
    ext ⟨μ, x⟩
    simp only [Dynamics.mem_homotopyIterateFixedLocus, mem_inter_iff, mem_prod, mem_preimage,
      mem_singleton_iff, sub_eq_zero, and_assoc]
  refine (Dynamics.isFixedPointIndex_finiteDimFixedPointIndex V).homotopy
    ⟨hU_open, hG_cont, ?_, ?_⟩
  · rintro ⟨μ, x⟩ hp
    obtain ⟨hμ, hx_cl, hfix⟩ := (Dynamics.mem_homotopyIterateFixedLocus 1 G U (μ, x)).mp hp
    refine ⟨hμ, ?_⟩; by_contra hxU
    exact hfr μ hμ x ⟨hx_cl, by rwa [hU_open.interior_eq]⟩ (sub_eq_self.mp hfix)
  · rw [hloc]; exact hcl_comp.of_isClosed_subset
      ((hG_cont.sub continuousOn_snd).preimage_isClosed_of_isClosed
        (isClosed_Icc.prod isClosed_closure) isClosed_singleton) inter_subset_left

/-- Normalization of `brouwerDegreeKer` for the identity map on `Metric.ball 0 R` ($R > 0$). -/
theorem brouwerDegreeKer_id_ball {R : ℝ} (hR : 0 < R) :
    brouwerDegreeKer (id : V → V) (Metric.ball (0 : V) R) = 1 := by
  rw [brouwerDegreeKer_apply, show (fun x : V ↦ x - id x) = fun _ ↦ (0 : V) by ext; simp]
  exact (Dynamics.isFixedPointIndex_finiteDimFixedPointIndex V).norm Metric.isOpen_ball
    (Metric.mem_ball_self hR)

/-- In dimension $1$, `brouwerDegreeKer (-id) (Metric.ball 0 R) = -1` for every $R > 0$. -/
theorem brouwerDegreeKer_neg_id_ball (hd : Module.finrank ℝ V = 1) {R : ℝ} (hR : 0 < R) :
    brouwerDegreeKer (fun x : V ↦ -x) (Metric.ball (0 : V) R) = -1 := by
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.ofFinrankEq (hd.trans (Module.finrank_fin_fun ℝ).symm)).trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm
  have hadm : Dynamics.IsIterateAdmissiblePair 1 (fun x : V ↦ x - -x) (Metric.ball (0 : V) R) :=
    isIterateAdmissiblePair_sub_of_ne_frontier Metric.isOpen_ball Metric.isBounded_ball
      continuousOn_neg fun x hx h0 ↦ by
        have hx0 : x = 0 := neg_eq_zero.mp h0
        subst hx0
        exact hx.2
          ((Metric.isOpen_ball (x := (0 : V)) (ε := R)).interior_eq.symm ▸ Metric.mem_ball_self hR)
  have hconj : (e ∘ (fun x : V ↦ x - -x) ∘ e.symm) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℝ) • y := by
    ext y : 1; simp [sub_neg_eq_add, two_smul]
  rw [brouwerDegreeKer_apply, Dynamics.finiteDimFixedPointIndex_eq_of_cle e hadm, hconj]
  let W : Set (EuclideanSpace ℝ (Fin 1)) := e.symm ⁻¹' Metric.ball (0 : V) R
  have h0W : (0 : EuclideanSpace ℝ (Fin 1)) ∈ W := by
    change (0 : EuclideanSpace ℝ (Fin 1)) ∈ e.symm ⁻¹' Metric.ball (0 : V) R
    rw [mem_preimage, map_zero]; exact Metric.mem_ball_self hR
  obtain ⟨r, hr, hballW⟩ := Metric.isOpen_iff.mp
    (Metric.isOpen_ball.preimage e.symm.continuous) 0 h0W
  have hadmW : Dynamics.IsIterateAdmissiblePair 1
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℝ) • y) W := by
    have h := hadm.comapHomeomorph e.toHomeomorph
    exact hconj ▸ h
  rw [(Dynamics.isFixedPointIndex_euclideanFixedPointIndex 1).excision hadmW
    (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 1))) (ε := r))
    hballW fun y ⟨hfix, _⟩ ↦ by
      have hfix' : (2 : ℝ) • y = y := hfix
      rw [two_smul, add_eq_left] at hfix'
      exact hfix' ▸ Metric.mem_ball_self hr]
  let Lneg : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (LinearEquiv.neg ℝ).toContinuousLinearEquiv
  have hdisp : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℝ) • y) =
      Dynamics.displacementMap Lneg := by
    ext y : 1; simp [Lneg, Dynamics.displacementMap_apply, sub_neg_eq_add, two_smul]
  rw [hdisp, ← Dynamics.brouwerTopologicalDegree_euclideanSpace_apply,
    ← Dynamics.affineShift_zero (Lneg : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
    ← Dynamics.brouwerDegree_euclideanSpace_eq,
    Dynamics.brouwerDegree_continuousLinearEquiv_ball Lneg hr]
  have hdet : ((Lneg : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :
      EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)).det = -1 := by
    have hcoe : ((Lneg : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :
        EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) = (-1 : ℝ) • LinearMap.id := by
      ext : 1; simp [Lneg]
    rw [hcoe, LinearMap.det_smul, LinearMap.det_id]
    norm_num
  change (SignType.sign ((Lneg : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)).det : ℤ) = -1
  rw [hdet, sign_neg (by norm_num : (-1 : ℝ) < 0)]; rfl

private noncomputable def euclideanBlockRotation (d : ℕ) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + d)) → EuclideanSpace ℝ (Fin (d + d)) :=
  fun x ↦
    let p := Dynamics.euclideanProdEquiv d d x
    Dynamics.euclideanProdVec
      (Real.cos (Real.pi * t) • p.1 - Real.sin (Real.pi * t) • p.2)
      (Real.sin (Real.pi * t) • p.1 + Real.cos (Real.pi * t) • p.2)

private lemma euclideanBlockRotation_neg_left_inv (d : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + d))) :
    euclideanBlockRotation d (-t) (euclideanBlockRotation d t x) = x := by
  apply (Dynamics.euclideanProdEquiv d d).injective
  simp only [euclideanBlockRotation, Dynamics.euclideanProdEquiv_euclideanProdVec,
    mul_neg, Real.cos_neg, Real.sin_neg, neg_smul, sub_neg_eq_add]
  have hcs : Real.cos (Real.pi * t) ^ 2 + Real.sin (Real.pi * t) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (Real.pi * t)
  ext : 1 <;>
    · simp only [smul_add, smul_sub, smul_smul, ← sq]
      rw [mul_comm (Real.sin (Real.pi * t)) (Real.cos (Real.pi * t))]
      calc _ = (Real.cos (Real.pi * t) ^ 2 + Real.sin (Real.pi * t) ^ 2) • _ := by
               rw [add_smul]; abel
        _ = _ := by rw [hcs, one_smul]

private lemma euclideanBlockRotation_zero_iff (d : ℕ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + d))) :
    euclideanBlockRotation d t x = 0 ↔ x = 0 := by
  have h0 : euclideanBlockRotation d t 0 = 0 := by simp [euclideanBlockRotation]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ h0⟩
  calc x = euclideanBlockRotation d (-t) (euclideanBlockRotation d t x) :=
        (euclideanBlockRotation_neg_left_inv d t x).symm
    _ = euclideanBlockRotation d (-t) (euclideanBlockRotation d t 0) := by rw [h, h0]
    _ = 0 := euclideanBlockRotation_neg_left_inv d t 0

/-- Negating a map multiplies its `brouwerDegreeKer` by `(-1) ^ Module.finrank ℝ V`. -/
theorem brouwerDegreeKer_neg {f : V → V} {U : Set V}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U)) (hfr : ∀ x ∈ frontier U, f x ≠ 0) :
    brouwerDegreeKer (fun x ↦ -f x) U =
      (-1 : ℤ) ^ Module.finrank ℝ V * brouwerDegreeKer f U := by
  let d : ℕ := Module.finrank ℝ V
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin d) := Dynamics.finiteDimEuclideanEquiv V
  let W : Set (EuclideanSpace ℝ (Fin d)) := e.symm ⁻¹' U
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := e ∘ f ∘ e.symm
  have hW_open : IsOpen W := hU_open.preimage e.symm.continuous
  have hW_bdd : Bornology.IsBounded W := by
    rw [Metric.isBounded_iff] at hU_bdd ⊢
    obtain ⟨C, hC⟩ := hU_bdd
    refine ⟨‖(e : V →L[ℝ] EuclideanSpace ℝ (Fin d))‖ * C, fun x hx y hy ↦ ?_⟩
    calc dist x y = ‖e (e.symm x - e.symm y)‖ := by
          rw [dist_eq_norm, map_sub, e.apply_symm_apply, e.apply_symm_apply]
      _ ≤ ‖(e : V →L[ℝ] EuclideanSpace ℝ (Fin d))‖ * ‖e.symm x - e.symm y‖ :=
          (e : V →L[ℝ] EuclideanSpace ℝ (Fin d)).le_opNorm _
      _ ≤ ‖(e : V →L[ℝ] EuclideanSpace ℝ (Fin d))‖ * C :=
          mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hC hx hy) (norm_nonneg _)
  have hg_cont : ContinuousOn g (closure W) :=
    e.continuous.comp_continuousOn
      (hf.comp e.symm.continuous.continuousOn (e.symm.continuous.closure_preimage_subset U))
  have hg_fr : ∀ y ∈ frontier W, g y ≠ 0 := fun y hy h0 ↦
    hfr (e.symm y) (e.symm.continuous.frontier_preimage_subset U hy)
      (e.injective (by simpa [g] using h0))
  have hdeg_eq (φ : V → V) (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (hφψ : ∀ y, e (φ (e.symm y)) = ψ y) :
      brouwerDegreeKer φ U = Dynamics.brouwerDegree ψ W 0 := by
    rw [brouwerDegreeKer_apply, Dynamics.finiteDimFixedPointIndex_def,
      Dynamics.indexComapHomeomorph_apply, Dynamics.brouwerDegree_euclideanSpace_eq,
      Dynamics.affineShift_zero, Dynamics.brouwerTopologicalDegree_euclideanSpace_apply]
    congr 1; ext y : 1
    change e (e.symm y - φ (e.symm y)) = y - ψ y
    rw [map_sub, e.apply_symm_apply, hφψ y]
  rw [hdeg_eq f g (fun _ ↦ rfl), hdeg_eq (fun x ↦ -f x) (fun y ↦ -g y) (fun y ↦ map_neg e _)]
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
  let P : Set (EuclideanSpace ℝ (Fin (d + d))) := Dynamics.euclideanProdSet B W
  let H : ℝ → EuclideanSpace ℝ (Fin (d + d)) → EuclideanSpace ℝ (Fin (d + d)) :=
    fun t x ↦ euclideanBlockRotation d t (Dynamics.euclideanProdMap (-id) g x)
  have hH_cont : ContinuousOn (Function.uncurry H) (Set.Icc (0 : ℝ) 1 ×ˢ closure P) := by
    rw [Dynamics.closure_euclideanProdSet]
    let φ : ℝ × EuclideanSpace ℝ (Fin (d + d)) →
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      fun q ↦ (-(Dynamics.euclideanProdEquiv d d q.2).1, g (Dynamics.euclideanProdEquiv d d q.2).2)
    have hφ_cont : ContinuousOn φ
        (Set.Icc (0 : ℝ) 1 ×ˢ Dynamics.euclideanProdSet (closure B) (closure W)) :=
      (continuous_fst.comp ((Dynamics.euclideanProdEquiv d d).continuous.comp
        continuous_snd)).neg.continuousOn.prodMk
        (hg_cont.comp (continuous_snd.comp ((Dynamics.euclideanProdEquiv d d).continuous.comp
          continuous_snd)).continuousOn fun _ hq ↦ hq.2.2)
    have hrot_cont : Continuous (fun r : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        Dynamics.euclideanProdVec
          (Real.cos (Real.pi * r.1) • r.2.1 - Real.sin (Real.pi * r.1) • r.2.2)
          (Real.sin (Real.pi * r.1) • r.2.1 + Real.cos (Real.pi * r.1) • r.2.2)) :=
      (Dynamics.euclideanProdEquiv d d).symm.continuous.comp
        ((((Real.continuous_cos.comp (continuous_const.mul continuous_fst)).smul
          (continuous_fst.comp continuous_snd)).sub
          ((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).smul
            (continuous_snd.comp continuous_snd))).prodMk
          (((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).smul
            (continuous_fst.comp continuous_snd)).add
            ((Real.continuous_cos.comp (continuous_const.mul continuous_fst)).smul
              (continuous_snd.comp continuous_snd))))
    refine (hrot_cont.comp_continuousOn (continuousOn_fst.prodMk hφ_cont)).congr fun q _ ↦ ?_
    simp [Function.uncurry, H, euclideanBlockRotation, Dynamics.euclideanProdMap_def, φ]
  have hH_fr : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (0 : EuclideanSpace ℝ (Fin (d + d))) ∉ H t '' frontier P := by
    intro t _; rw [Dynamics.frontier_euclideanProdSet]; rintro ⟨x, hx | hx, hEq⟩
    · have hp0 := congrArg (Dynamics.euclideanProdEquiv d d)
        ((euclideanBlockRotation_zero_iff d t _).mp hEq)
      rw [Dynamics.euclideanProdEquiv_euclideanProdMap, map_zero] at hp0
      have h2 : (Dynamics.euclideanProdEquiv d d x).2 ∈ frontier W := hx.2
      exact hg_fr _ h2 (congrArg Prod.snd hp0)
    · have hp0 := congrArg (Dynamics.euclideanProdEquiv d d)
        ((euclideanBlockRotation_zero_iff d t _).mp hEq)
      rw [Dynamics.euclideanProdEquiv_euclideanProdMap, map_zero] at hp0
      have h1 : (Dynamics.euclideanProdEquiv d d x).1 ∈ frontier B := hx.1
      have hx1 : (Dynamics.euclideanProdEquiv d d x).1 = 0 :=
        neg_eq_zero.mp (congrArg Prod.fst hp0)
      have hmem0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior B := by
        rw [Metric.isOpen_ball.interior_eq]
        exact Metric.mem_ball_self zero_lt_one
      rw [hx1] at h1
      exact h1.2 hmem0
  have hhom := Dynamics.brouwerDegree_homotopy_invariant
    (Dynamics.isOpen_euclideanProdSet Metric.isOpen_ball hW_open)
    (Dynamics.isBounded_euclideanProdSet Metric.isBounded_ball hW_bdd)
    hH_cont (y := fun _ ↦ 0) continuousOn_const hH_fr (right_mem_Icc.mpr zero_le_one)
  have hH0 : H 0 = Dynamics.euclideanProdMap (-id) g := by
    ext x : 1; apply (Dynamics.euclideanProdEquiv d d).injective
    simp [H, euclideanBlockRotation, Dynamics.euclideanProdMap_def]
  have hH1 : H 1 = Dynamics.euclideanProdMap id (fun y ↦ -g y) := by
    ext x : 1; apply (Dynamics.euclideanProdEquiv d d).injective
    simp [H, euclideanBlockRotation, Dynamics.euclideanProdMap_def, neg_smul]
  rw [hH0, hH1] at hhom
  let Lneg : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (LinearEquiv.neg ℝ).toContinuousLinearEquiv
  have hLneg_coe : (Lneg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = -id := by
    ext x : 1; simp [Lneg]
  have hadm_g : Dynamics.IsAdmissibleTriple g W 0 :=
    ⟨hW_open, hW_bdd, hg_cont, fun ⟨y, hy, h0⟩ ↦ hg_fr y hy h0⟩
  have hadm_neg_g : Dynamics.IsAdmissibleTriple (fun y ↦ -g y) W 0 :=
    ⟨hW_open, hW_bdd, hg_cont.neg, fun ⟨y, hy, h0⟩ ↦ hg_fr y hy (neg_eq_zero.mp h0)⟩
  have hdeg_Lneg : Dynamics.brouwerDegree (-id : EuclideanSpace ℝ (Fin d) → _) B 0 =
      (-1 : ℤ) ^ d := by
    rw [← hLneg_coe, Dynamics.brouwerDegree_continuousLinearEquiv_ball Lneg zero_lt_one]
    have hdet : ((Lneg : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det = (-1 : ℝ) ^ d := by
      have hcoe : ((Lneg : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = (-1 : ℝ) • LinearMap.id := by
        ext : 1; simp [Lneg]
      rw [hcoe, LinearMap.det_smul, LinearMap.det_id, mul_one]; simp
    change (SignType.sign ((Lneg : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det : ℤ) = (-1 : ℤ) ^ d
    rw [hdet]
    induction d with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, sign_mul, SignType.coe_mul, ih,
        sign_neg (by norm_num : (-1 : ℝ) < 0)]; rfl
  calc Dynamics.brouwerDegree (fun y ↦ -g y) W 0
      = Dynamics.brouwerDegree id B 0 * Dynamics.brouwerDegree (fun y ↦ -g y) W 0 := by
        rw [Dynamics.brouwerDegree_id Metric.isOpen_ball Metric.isBounded_ball
          (Metric.mem_ball_self zero_lt_one), one_mul]
    _ = Dynamics.brouwerDegree (Dynamics.euclideanProdMap id (fun y ↦ -g y)) P 0 := by
        rw [← Dynamics.euclideanProdVec_zero,
          Dynamics.brouwerDegree_euclideanProdMap
            (Dynamics.isAdmissibleTriple_id Metric.isOpen_ball Metric.isBounded_ball
              (Metric.mem_ball_self zero_lt_one)) hadm_neg_g]
    _ = Dynamics.brouwerDegree (Dynamics.euclideanProdMap (-id) g) P 0 := hhom
    _ = Dynamics.brouwerDegree (-id : EuclideanSpace ℝ (Fin d) → _) B 0 *
          Dynamics.brouwerDegree g W 0 := by
        rw [← Dynamics.euclideanProdVec_zero,
          Dynamics.brouwerDegree_euclideanProdMap
            (hLneg_coe ▸ Dynamics.isAdmissibleTriple_continuousLinearEquiv_ball Lneg zero_lt_one)
            hadm_g]
    _ = (-1 : ℤ) ^ Module.finrank ℝ V * Dynamics.brouwerDegree g W 0 := by
        rw [hdeg_Lneg]

end FiniteDimBrouwerDegree

section MawhinContinuationTheorem

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {DomL : Submodule ℝ X}

private lemma isBounded_preimage_subtypeVal {W : Submodule ℝ X} {S : Set X}
    (hS : Bornology.IsBounded S) : Bornology.IsBounded ((Subtype.val : W → X) ⁻¹' S) := by
  rw [Metric.isBounded_iff] at hS ⊢
  obtain ⟨C, hC⟩ := hS; exact ⟨C, fun _ hx _ hy ↦ hC hx hy⟩

private lemma isCompact_closure_of_isBounded_subset_finiteDim (W : Submodule ℝ X)
    [FiniteDimensional ℝ W] {S : Set X} (hS_bdd : Bornology.IsBounded S)
    (hS_sub : S ⊆ (W : Set X)) : IsCompact (closure S) := by
  let T : Set W := (Subtype.val : W → X) ⁻¹' S
  have hT_comp : IsCompact (closure T) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (isBounded_preimage_subtypeVal hS_bdd).closure
  have hsub_cl : S ⊆ Subtype.val '' closure T :=
    fun x hx ↦ ⟨⟨x, hS_sub hx⟩, subset_closure hx, rfl⟩
  have hcl_sub : closure S ⊆ Subtype.val '' closure T :=
    closure_minimal hsub_cl (hT_comp.image continuous_subtype_val).isClosed
  have hcl_sup : Subtype.val '' closure T ⊆ closure S :=
    image_subset_iff.mpr (continuous_subtype_val.closure_preimage_subset S)
  rw [subset_antisymm hcl_sub hcl_sup]; exact hT_comp.image continuous_subtype_val

private noncomputable def mawhinHomotopy (L : DomL →ₗ[ℝ] Y)
    (P : X →L[ℝ] X) (Q : Y →L[ℝ] Y) (hQproj : Q.comp Q = Q)
    (hQker : LinearMap.ker (Q : Y →ₗ[ℝ] Y) = LinearMap.range L)
    (K_P : LinearMap.range L →ₗ[ℝ] DomL)
    (J : LinearMap.range (Q : Y →ₗ[ℝ] Y) ≃L[ℝ] kerSubmodule L)
    (N : X → Y) (lam : ℝ) (x : X) : X :=
  P x + (J ⟨Q (N x), LinearMap.mem_range_self (Q : Y →ₗ[ℝ] Y) (N x)⟩ : X) +
    lam • rightInvComplComp L Q hQproj hQker K_P N x

private lemma mawhinHomotopy_mem_kerSubmodule_at_zero (L : DomL →ₗ[ℝ] Y)
    {P : X →L[ℝ] X} (hPrange : LinearMap.range (P : X →ₗ[ℝ] X) = kerSubmodule L)
    (Q : Y →L[ℝ] Y) (hQproj : Q.comp Q = Q)
    (hQker : LinearMap.ker (Q : Y →ₗ[ℝ] Y) = LinearMap.range L)
    (K_P : LinearMap.range L →ₗ[ℝ] DomL)
    (J : LinearMap.range (Q : Y →ₗ[ℝ] Y) ≃L[ℝ] kerSubmodule L)
    (N : X → Y) (x : X) :
    mawhinHomotopy L P Q hQproj hQker K_P J N 0 x ∈ kerSubmodule L := by
  simp only [mawhinHomotopy, zero_smul, add_zero]
  refine (kerSubmodule L).add_mem ?_ (J _).2
  rw [← hPrange]; exact LinearMap.mem_range_self (P : X →ₗ[ℝ] X) x

private lemma projector_fix_of_mem_kerSubmodule {L : DomL →ₗ[ℝ] Y}
    {P : X →L[ℝ] X} (hPproj : P.comp P = P)
    (hPrange : LinearMap.range (P : X →ₗ[ℝ] X) = kerSubmodule L)
    {x : X} (hx : x ∈ kerSubmodule L) : P x = x := by
  rcases (by rwa [← hPrange] at hx : x ∈ LinearMap.range (P : X →ₗ[ℝ] X)) with ⟨y, hy⟩
  calc P x = P (P y) := congrArg P hy.symm
    _ = (P.comp P) y := rfl
    _ = P y := by rw [hPproj]
    _ = x := hy

private lemma mawhinHomotopy_fixed_zero_iff (L : DomL →ₗ[ℝ] Y)
    {P : X →L[ℝ] X} (hPproj : P.comp P = P)
    (hPrange : LinearMap.range (P : X →ₗ[ℝ] X) = kerSubmodule L)
    (Q : Y →L[ℝ] Y) (hQproj : Q.comp Q = Q)
    (hQker : LinearMap.ker (Q : Y →ₗ[ℝ] Y) = LinearMap.range L)
    (K_P : LinearMap.range L →ₗ[ℝ] DomL)
    (J : LinearMap.range (Q : Y →ₗ[ℝ] Y) ≃L[ℝ] kerSubmodule L)
    (N : X → Y) (x : X) :
    mawhinHomotopy L P Q hQproj hQker K_P J N 0 x = x ↔
      x ∈ kerSubmodule L ∧ Q (N x) = 0 := by
  refine ⟨fun hfix ↦ ?_, fun ⟨hxker, hQNx⟩ ↦ ?_⟩
  · have hxker : x ∈ kerSubmodule L :=
      hfix ▸ mawhinHomotopy_mem_kerSubmodule_at_zero L hPrange Q hQproj hQker K_P J N x
    have hPx := projector_fix_of_mem_kerSubmodule hPproj hPrange hxker
    have hJ0 : (J ⟨Q (N x), LinearMap.mem_range_self (Q : Y →ₗ[ℝ] Y) (N x)⟩ : X) = 0 := by
      have h0 : P x + (J ⟨Q (N x), LinearMap.mem_range_self (Q : Y →ₗ[ℝ] Y) (N x)⟩ : X) = x := by
        simpa [mawhinHomotopy] using hfix
      rwa [hPx, add_eq_left] at h0
    have hQ0 : (⟨Q (N x), LinearMap.mem_range_self (Q : Y →ₗ[ℝ] Y) (N x)⟩ :
        LinearMap.range (Q : Y →ₗ[ℝ] Y)) = 0 :=
      J.injective ((Subtype.ext hJ0).trans (map_zero J).symm)
    exact ⟨hxker, congrArg (Subtype.val : LinearMap.range (Q : Y →ₗ[ℝ] Y) → Y) hQ0⟩
  · have hQ0 : (⟨Q (N x), LinearMap.mem_range_self (Q : Y →ₗ[ℝ] Y) (N x)⟩ :
        LinearMap.range (Q : Y →ₗ[ℝ] Y)) = 0 := Subtype.ext hQNx
    simp [mawhinHomotopy, projector_fix_of_mem_kerSubmodule hPproj hPrange hxker, hQ0]

private lemma mawhinHomotopy_fixed_iff_of_ne_zero (L : DomL →ₗ[ℝ] Y)
    {P : X →L[ℝ] X} (hPproj : P.comp P = P)
    (hPrange : LinearMap.range (P : X →ₗ[ℝ] X) = kerSubmodule L)
    (Q : Y →L[ℝ] Y) (hQproj : Q.comp Q = Q)
    (hQker : LinearMap.ker (Q : Y →ₗ[ℝ] Y) = LinearMap.range L)
    (K_P : LinearMap.range L →ₗ[ℝ] DomL)
    (hLK : ∀ y : LinearMap.range L, L (K_P y) = y.1)
    (hPK : ∀ y : LinearMap.range L, P (K_P y : X) = 0)
    (hKL : ∀ u : DomL, (K_P ⟨L u, LinearMap.mem_range_self L u⟩ : X) = (u : X) - P (u : X))
    (J : LinearMap.range (Q : Y →ₗ[ℝ] Y) ≃L[ℝ] kerSubmodule L)
    (N : X → Y) {lam : ℝ} (hlam : lam ≠ 0) (x : X) :
    mawhinHomotopy L P Q hQproj hQker K_P J N lam x = x ↔
      ∃ u : DomL, (u : X) = x ∧ L u = lam • N x := by
  refine ⟨fun hfix ↦ ?_, fun ⟨u, hux, hLu⟩ ↦ ?_⟩
  · have hP_apply : P (mawhinHomotopy L P Q hQproj hQker K_P J N lam x) =
        P x + (J ⟨Q (N x), LinearMap.mem_range_self (Q : Y →ₗ[ℝ] Y) (N x)⟩ : X) := by
      simp only [mawhinHomotopy, map_add, map_smul, rightInvComplComp_apply, hPK, smul_zero,
        add_zero]
      rw [← ContinuousLinearMap.comp_apply, hPproj,
        projector_fix_of_mem_kerSubmodule hPproj hPrange (J _).2]
    have hJ0 : (J ⟨Q (N x), LinearMap.mem_range_self (Q : Y →ₗ[ℝ] Y) (N x)⟩ : X) = 0 := by
      have hP_eq : P x = P (mawhinHomotopy L P Q hQproj hQker K_P J N lam x) := by rw [hfix]
      rw [hP_apply] at hP_eq; exact add_eq_left.mp hP_eq.symm
    have hQ0 : (⟨Q (N x), LinearMap.mem_range_self (Q : Y →ₗ[ℝ] Y) (N x)⟩ :
        LinearMap.range (Q : Y →ₗ[ℝ] Y)) = 0 :=
      J.injective ((Subtype.ext hJ0).trans (map_zero J).symm)
    have hQNx : Q (N x) = 0 :=
      congrArg (Subtype.val : LinearMap.range (Q : Y →ₗ[ℝ] Y) → Y) hQ0
    have hPx_ker : P x ∈ kerSubmodule L := by
      rw [← hPrange]; exact LinearMap.mem_range_self (P : X →ₗ[ℝ] X) x
    rcases (mem_kerSubmodule_iff L _).mp hPx_ker with ⟨p₀, hLp₀, hp₀_eq⟩
    let y_range : LinearMap.range L :=
      ⟨N x - Q (N x), sub_projector_mem_range L hQproj hQker (N x)⟩
    refine ⟨p₀ + lam • K_P y_range, ?_, ?_⟩
    · simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, hp₀_eq]
      simpa [mawhinHomotopy, hJ0] using hfix
    · rw [map_add, map_smul, hLp₀, zero_add, hLK y_range]; simp [y_range, hQNx]
  · have hQ_Lu : Q (L u) = 0 := by
      change (Q : Y →ₗ[ℝ] Y) (L u) = 0
      rw [← LinearMap.mem_ker, hQker]; exact LinearMap.mem_range_self L u
    have hQNx : Q (N x) = 0 := by
      rw [hLu, map_smul] at hQ_Lu; exact (smul_eq_zero.mp hQ_Lu).resolve_left hlam
    have hQ0 : (⟨Q (N x), LinearMap.mem_range_self (Q : Y →ₗ[ℝ] Y) (N x)⟩ :
        LinearMap.range (Q : Y →ₗ[ℝ] Y)) = 0 := Subtype.ext hQNx
    let y₁ : LinearMap.range L :=
      ⟨N x - Q (N x), sub_projector_mem_range L hQproj hQker (N x)⟩
    have hy_rel : lam • y₁ = ⟨L u, LinearMap.mem_range_self L u⟩ :=
      Subtype.ext (by change lam • (N x - Q (N x)) = L u; rw [hQNx, sub_zero, hLu])
    have hK_rel : lam • rightInvComplComp L Q hQproj hQker K_P N x = (u : X) - P (u : X) := by
      calc lam • rightInvComplComp L Q hQproj hQker K_P N x
          = (K_P (lam • y₁) : X) := by rw [map_smul]; rfl
        _ = (u : X) - P (u : X) := by rw [hy_rel, hKL u]
    simp only [mawhinHomotopy, hQ0, map_zero, ZeroMemClass.coe_zero, add_zero, hK_rel, hux]; abel

/-- **Mawhin's Continuation Theorem**: let $L : \mathrm{Dom}\,L \subseteq X \to Y$ be a Fredholm
operator of index zero between real Banach spaces, with projectors $P, Q$, right inverse $K_P$,
isomorphism $J : \mathrm{Im}\,Q \simeq \ker L$, open bounded $\Omega \subseteq X$, and
$N : X \to Y$ continuous on $\overline{\Omega}$ and $L$-compact on $\overline{\Omega}$. If
1. $Lu \ne \lambda N u$ for all $\lambda \in (0, 1)$ and
   $u \in \mathrm{Dom}\,L \cap \partial\Omega$,
2. $QNx \ne 0$ for all $x \in \ker L \cap \partial\Omega$ and
   $\deg(JQN, \Omega \cap \ker L, 0) \ne 0$,
then $Lu = Nu$ has at least one solution $u \in \mathrm{Dom}\,L \cap \overline{\Omega}$.
-/
theorem mawhin_continuation_theorem
    {L : DomL →ₗ[ℝ] Y} (hL : IsFredholmIndexZero L)
    {P : X →L[ℝ] X} {Q : Y →L[ℝ] Y} (hPproj : P.comp P = P)
    (hPrange : LinearMap.range (P : X →ₗ[ℝ] X) = kerSubmodule L)
    (hQproj : Q.comp Q = Q) (hQker : LinearMap.ker (Q : Y →ₗ[ℝ] Y) = LinearMap.range L)
    {K_P : LinearMap.range L →ₗ[ℝ] DomL}
    (hLK : ∀ y : LinearMap.range L, L (K_P y) = y.1)
    (hPK : ∀ y : LinearMap.range L, P (K_P y : X) = 0)
    (hKL : ∀ u : DomL, (K_P ⟨L u, LinearMap.mem_range_self L u⟩ : X) = (u : X) - P (u : X))
    (J : LinearMap.range (Q : Y →ₗ[ℝ] Y) ≃L[ℝ] kerSubmodule L)
    {Ω : Set X} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {N : X → Y} (hN_cont : ContinuousOn N (closure Ω))
    (hN_comp : IsLCompactOn L Q hQproj hQker K_P N Ω)
    (h_homotopy : ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ u : DomL,
      (u : X) ∈ frontier Ω → L u ≠ lam • N (u : X))
    (h_ker_ne : ∀ x ∈ (kerSubmodule L : Set X) ∩ frontier Ω, Q (N x) ≠ 0)
    (h_deg : @brouwerDegreeKer (kerSubmodule L) _ _ hL.finiteDimensional_kerSubmodule
      (fun z : kerSubmodule L ↦
        J ⟨Q (N z), LinearMap.mem_range_self (Q : Y →ₗ[ℝ] Y) (N z)⟩)
      {z : kerSubmodule L | (z : X) ∈ Ω} ≠ 0) :
    ∃ u : DomL, (u : X) ∈ closure Ω ∧ L u = N (u : X) := by
  have _ : FiniteDimensional ℝ (kerSubmodule L) := hL.finiteDimensional_kerSubmodule
  let M := mawhinHomotopy L P Q hQproj hQker K_P J N
  by_cases hfr1 : ∃ x ∈ frontier Ω, M 1 x = x
  · obtain ⟨x, hx_fr, hfix1⟩ := hfr1
    obtain ⟨u, hux, hLu⟩ := (mawhinHomotopy_fixed_iff_of_ne_zero L hPproj hPrange Q hQproj hQker
      K_P hLK hPK hKL J N one_ne_zero x).mp hfix1
    exact ⟨u, hux.symm ▸ hx_fr.1, by simpa [hux] using hLu⟩
  · push Not at hfr1
    have hfr_all : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, M lam x ≠ x := by
      intro lam hlam x hx_fr hfix
      rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
      · obtain ⟨hxker, hQNx⟩ := (mawhinHomotopy_fixed_zero_iff L hPproj hPrange Q hQproj hQker
          K_P J N x).mp hfix
        exact h_ker_ne x ⟨hxker, hx_fr⟩ hQNx
      · rcases eq_or_lt_of_le hlam.2 with rfl | hlam_lt
        · exact hfr1 x hx_fr hfix
        · obtain ⟨u, hux, hLu⟩ := (mawhinHomotopy_fixed_iff_of_ne_zero L hPproj hPrange Q hQproj
            hQker K_P hLK hPK hKL J N hlam_pos.ne' x).mp hfix
          exact h_homotopy lam ⟨hlam_pos, hlam_lt⟩ u (hux.symm ▸ hx_fr) (by simpa [hux] using hLu)
    let qMap : X → LinearMap.range (Q : Y →ₗ[ℝ] Y) :=
      fun x ↦ ⟨Q (N x), LinearMap.mem_range_self (Q : Y →ₗ[ℝ] Y) (N x)⟩
    have hqMap_cont : ContinuousOn qMap (closure Ω) :=
      Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (Q.continuous.comp_continuousOn hN_cont)
    have hJ_cont : ContinuousOn (fun x ↦ (J (qMap x) : X)) (closure Ω) :=
      continuous_subtype_val.comp_continuousOn (J.continuous.comp_continuousOn hqMap_cont)
    have hM_cont_cl : ContinuousOn (fun p : ℝ × X ↦ M p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω) :=
      ((P.continuous.comp continuous_snd).continuousOn.add
        (hJ_cont.comp continuousOn_snd mapsTo_snd_prod)).add
        (continuousOn_fst.smul (hN_comp.2.1.comp continuousOn_snd mapsTo_snd_prod))
    have hK₁ := @isCompact_closure_of_isBounded_subset_finiteDim X _ _ (kerSubmodule L)
      hL.finiteDimensional_kerSubmodule _
      (P.lipschitzWith.isBounded_image hΩ_bdd.closure) (by
        rintro _ ⟨x, _, rfl⟩; rw [← hPrange]; exact LinearMap.mem_range_self (P : X →ₗ[ℝ] X) x)
    have hJ_bdd : Bornology.IsBounded ((fun x ↦ (J (qMap x) : X)) '' closure Ω) := by
      have hQ_bdd := hN_comp.1
      rw [Metric.isBounded_iff] at hQ_bdd ⊢
      obtain ⟨C, hC⟩ := hQ_bdd
      refine ⟨‖(J : LinearMap.range (Q : Y →ₗ[ℝ] Y) →L[ℝ] kerSubmodule L)‖ * C, ?_⟩
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
      have hsub : (J (qMap x₁) : X) - (J (qMap x₂) : X) = (J (qMap x₁ - qMap x₂) : X) := by
        rw [← Submodule.coe_sub, ← map_sub]
      rw [dist_eq_norm, hsub, Submodule.norm_coe]
      refine ((J : LinearMap.range (Q : Y →ₗ[ℝ] Y) →L[ℝ] kerSubmodule L).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [← Submodule.norm_coe, Submodule.coe_sub, ← dist_eq_norm]
      exact hC ⟨N x₁, ⟨x₁, hx₁, rfl⟩, rfl⟩ ⟨N x₂, ⟨x₂, hx₂, rfl⟩, rfl⟩
    have hK₂ := @isCompact_closure_of_isBounded_subset_finiteDim X _ _ (kerSubmodule L)
      hL.finiteDimensional_kerSubmodule _ hJ_bdd (by rintro _ ⟨x, _, rfl⟩; exact (J (qMap x)).2)
    let K_all : Set X := (closure (P '' closure Ω) +
      closure ((fun x ↦ (J (qMap x) : X)) '' closure Ω)) +
      (fun q : ℝ × X ↦ q.1 • q.2) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ closure (rightInvComplComp L Q hQproj hQker K_P N '' closure Ω))
    have hK_all : IsCompact K_all := (hK₁.add hK₂).add
      ((isCompact_Icc.prod hN_comp.2.2).image (continuous_fst.smul continuous_snd))
    have hM_img_K : (fun p : ℝ × X ↦ M p.1 p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω) ⊆ K_all := by
      rintro _ ⟨⟨lam, x⟩, ⟨hlam, hx⟩, rfl⟩
      exact Set.add_mem_add (Set.add_mem_add (subset_closure ⟨x, hx, rfl⟩)
        (subset_closure ⟨x, hx, rfl⟩))
        ⟨(lam, rightInvComplComp L Q hQproj hQker K_P N x),
          ⟨hlam, subset_closure ⟨x, hx, rfl⟩⟩, rfl⟩
    have hM_cl_comp :
        IsCompact (closure ((fun p : ℝ × X ↦ M p.1 p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ Ω))) :=
      hK_all.of_isClosed_subset isClosed_closure
        (closure_minimal ((image_mono (Set.prod_mono Subset.rfl subset_closure)).trans hM_img_K)
          hK_all.isClosed)
    have hM_fix_comp : IsCompact {x ∈ Ω | ∃ lam ∈ Set.Icc (0 : ℝ) 1, M lam x = x} := by
      let Z : Set (ℝ × X) := (Set.Icc (0 : ℝ) 1 ×ˢ (closure Ω ∩ K_all)) ∩
        (fun p : ℝ × X ↦ (M p.1 p.2, p.2)) ⁻¹' diagonal X
      have hZ_comp : IsCompact Z :=
        (isCompact_Icc.prod (hK_all.inter_left isClosed_closure)).of_isClosed_subset
          (((hM_cont_cl.mono (Set.prod_mono Subset.rfl inter_subset_left)).prodMk
            continuousOn_snd).preimage_isClosed_of_isClosed
            (isClosed_Icc.prod (isClosed_closure.inter hK_all.isClosed)) isClosed_diagonal)
          inter_subset_left
      have hEq : {x ∈ Ω | ∃ lam ∈ Set.Icc (0 : ℝ) 1, M lam x = x} = Prod.snd '' Z := by
        ext x
        refine ⟨fun ⟨hxΩ, lam, hlam, hfix⟩ ↦ ⟨(lam, x),
          ⟨⟨hlam, subset_closure hxΩ, hfix ▸ hM_img_K ⟨(lam, x), ⟨hlam, subset_closure hxΩ⟩, rfl⟩⟩,
            hfix⟩, rfl⟩, ?_⟩
        rintro ⟨⟨lam, y⟩, ⟨⟨hlam, hy_cl, _⟩, hfix⟩, rfl⟩
        refine ⟨?_, lam, hlam, hfix⟩; by_contra hyΩ
        exact hfr_all lam hlam y ⟨hy_cl, by rwa [hΩ_open.interior_eq]⟩ hfix
      rw [hEq]; exact hZ_comp.image continuous_snd
    have hM_hom : Dynamics.IsCompactAdmissibleHomotopyOn M Ω :=
      ⟨hΩ_open, hM_cont_cl.mono (prod_mono Subset.rfl subset_closure), hM_cl_comp, hM_fix_comp⟩
    have hM0_adm : Dynamics.IsCompactAdmissibleOn (M 0) Ω :=
      hM_hom.at_mem (left_mem_Icc.mpr zero_le_one)
    let g_V : kerSubmodule L → kerSubmodule L := fun z ↦ ⟨M 0 z.1,
      mawhinHomotopy_mem_kerSubmodule_at_zero L hPrange Q hQproj hQker K_P J N z.1⟩
    have hgf_eq : g_V = fun z : kerSubmodule L ↦ z - (-J (qMap z.1)) := funext fun z ↦
      Subtype.ext (by
        simp [g_V, M, mawhinHomotopy, qMap, projector_fix_of_mem_kerSubmodule hPproj hPrange z.2,
          sub_neg_eq_add])
    have hJ_V_cont : ContinuousOn (fun z : kerSubmodule L ↦ J (qMap z.1))
        (closure ((Subtype.val : kerSubmodule L → X) ⁻¹' Ω)) :=
      J.continuous.comp_continuousOn (hqMap_cont.comp continuous_subtype_val.continuousOn
        ((continuous_subtype_val (p := (· ∈ kerSubmodule L))).closure_preimage_subset Ω))
    have hfr_V : ∀ z ∈ frontier ((Subtype.val : kerSubmodule L → X) ⁻¹' Ω), J (qMap z.1) ≠ 0 := by
      intro z hz h0
      have hQ0 : qMap z.1 = 0 := J.injective (h0.trans (map_zero J).symm)
      exact h_ker_ne z.1
        ⟨z.2, (continuous_subtype_val (p := (· ∈ kerSubmodule L))).frontier_preimage_subset Ω hz⟩
        (congrArg (Subtype.val : LinearMap.range (Q : Y →ₗ[ℝ] Y) → Y) hQ0)
    have hpt (x : {x ∈ Ω | M 0 x = x}) : ∃ r > 0, Metric.closedBall x.1 r ⊆ Ω := by
      obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hΩ_open x.1 x.2.1
      exact ⟨min (δ / 2) 1, lt_min (half_pos hδ) zero_lt_one,
        (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hδ))).trans hb⟩
    choose r hr_pos hr_sub using hpt
    obtain ⟨s, hsF0⟩ := hM0_adm.2.2.2.elim_finite_subcover
      (fun x : {x ∈ Ω | M 0 x = x} ↦ Metric.ball x.1 (r x))
      (fun _ ↦ Metric.isOpen_ball)
      fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩
    let W : Set X := ⋃ x ∈ s, Metric.ball x.1 (r x)
    have hWo : IsOpen W := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have hWcl : closure W ⊆ Ω :=
      (closure_minimal (iUnion₂_mono fun _ _ ↦ Metric.ball_subset_closedBall)
        (isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall)).trans
        (iUnion₂_subset fun x _ ↦ hr_sub x)
    have hA0 : Dynamics.IsLeraySchauderApprox (M 0) Ω W (kerSubmodule L) (M 0) :=
      ⟨hWo, (Bornology.isBounded_biUnion_finset s).mpr fun _ _ ↦ Metric.isBounded_ball,
        hsF0, hWcl, hL.finiteDimensional_kerSubmodule,
        (hM_cont_cl.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hx ↦ ⟨left_mem_Icc.mpr zero_le_one, hx⟩).mono (hWcl.trans subset_closure),
        fun x _ ↦ mawhinHomotopy_mem_kerSubmodule_at_zero L hPrange Q hQproj hQker K_P J N x,
        fun x hx ↦ by
          rw [sub_self, norm_zero, norm_pos_iff, sub_ne_zero]
          exact fun hfix ↦ hx.2 (hWo.interior_eq.symm ▸ hsF0 ⟨hWcl hx.1, hfix.symm⟩)⟩
    have hadm_V : Dynamics.IsIterateAdmissiblePair 1 g_V
        ((Subtype.val : kerSubmodule L → X) ⁻¹' Ω) := by
      rw [hgf_eq]
      exact isIterateAdmissiblePair_sub_of_ne_frontier
        (hΩ_open.preimage continuous_subtype_val) (isBounded_preimage_subtypeVal hΩ_bdd)
        hJ_V_cont.neg fun z hz h0 ↦ hfr_V z hz (neg_eq_zero.mp h0)
    have h_idx0 : Dynamics.leraySchauderIndex (M 0) Ω =
        Dynamics.finiteDimFixedPointIndex g_V ((Subtype.val : kerSubmodule L → X) ⁻¹' Ω) := by
      rw [Dynamics.leraySchauderIndex_eq_of_approx hM0_adm hA0,
        show Dynamics.restrictToSubmodule (kerSubmodule L) (M 0) = g_V from funext fun z ↦
          Subtype.ext (Dynamics.restrictToSubmodule_coe
            (mawhinHomotopy_mem_kerSubmodule_at_zero L hPrange Q hQproj hQker K_P J N z.1))]
      exact ((Dynamics.isFixedPointIndex_finiteDimFixedPointIndex (kerSubmodule L)).excision
        hadm_V (hWo.preimage continuous_subtype_val)
        (preimage_mono (subset_closure.trans hWcl))
        fun z ⟨hfix, hz_cl⟩ ↦ hsF0 ⟨hadm_V.subset ⟨hfix, hz_cl⟩, congrArg Subtype.val hfix⟩).symm
    have h_idx0_ne : Dynamics.leraySchauderIndex (M 0) Ω ≠ 0 := by
      rw [h_idx0, hgf_eq,
        ← @brouwerDegreeKer_apply (kerSubmodule L) _ _ hL.finiteDimensional_kerSubmodule,
        @brouwerDegreeKer_neg (kerSubmodule L) _ _ hL.finiteDimensional_kerSubmodule
          _ _ (hΩ_open.preimage continuous_subtype_val)
          (isBounded_preimage_subtypeVal hΩ_bdd) hJ_V_cont hfr_V]
      exact mul_ne_zero (pow_ne_zero _ (by decide)) h_deg
    have h_idx1_ne : Dynamics.leraySchauderIndex (M 1) Ω ≠ 0 := by
      rwa [← Dynamics.leraySchauderIndex_homotopy hM_hom]
    obtain ⟨x, hxΩ, hfix1⟩ := Dynamics.exists_fixedPoint_of_leraySchauderIndex_ne_zero
      (hM_hom.at_mem (right_mem_Icc.mpr zero_le_one)) h_idx1_ne
    obtain ⟨u, hux, hLu⟩ := (mawhinHomotopy_fixed_iff_of_ne_zero L hPproj hPrange Q hQproj hQker
      K_P hLK hPK hKL J N one_ne_zero x).mp hfix1
    exact ⟨u, hux.symm ▸ subset_closure hxΩ, by simpa [hux] using hLu⟩

/-- Non-vacuity benchmark witness on `ℝ`: the zero operator $L = 0$ on $\mathbb{R}$ is Fredholm
of index zero, $N(x) = x - \frac{1}{2}$ is $L$-compact on $\overline{B_1(0)}$, and
`mawhin_continuation_theorem` produces the solution $u = \frac{1}{2} \in \overline{B_1(0)}$. -/
theorem mawhin_continuation_benchmark_real :
    IsFredholmIndexZero (0 : (⊤ : Submodule ℝ ℝ) →ₗ[ℝ] ℝ) ∧
      ∃ u : (⊤ : Submodule ℝ ℝ), (u : ℝ) ∈ closure (Metric.ball (0 : ℝ) 1) ∧
        (0 : (⊤ : Submodule ℝ ℝ) →ₗ[ℝ] ℝ) u = (u : ℝ) - 1 / 2 := by
  let DomL : Submodule ℝ ℝ := ⊤
  let L : DomL →ₗ[ℝ] ℝ := 0
  let Ω : Set ℝ := Metric.ball (0 : ℝ) 1
  let N : ℝ → ℝ := fun x ↦ x - 1 / 2
  change IsFredholmIndexZero L ∧ ∃ u : DomL, (u : ℝ) ∈ closure Ω ∧ L u = N (u : ℝ)
  have hker : LinearMap.ker L = ⊤ := LinearMap.ker_zero
  have hrange : LinearMap.range L = ⊥ := LinearMap.range_zero
  have hkerSub : kerSubmodule L = ⊤ := by simp [kerSubmodule, hker, DomL]
  have hL_fred : IsFredholmIndexZero L :=
    ⟨hrange ▸ isClosed_singleton, hker ▸ inferInstance, hrange ▸ inferInstance,
      by rw [hker, hrange, finrank_top, (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq,
        finrank_top]⟩
  let P : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let Q : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have hPrange : LinearMap.range (P : ℝ →ₗ[ℝ] ℝ) = kerSubmodule L :=
    hkerSub ▸ LinearMap.range_id
  have hQker : LinearMap.ker (Q : ℝ →ₗ[ℝ] ℝ) = LinearMap.range L :=
    hrange ▸ LinearMap.ker_id
  let J : LinearMap.range (Q : ℝ →ₗ[ℝ] ℝ) ≃L[ℝ] kerSubmodule L :=
    ((LinearEquiv.ofTop (LinearMap.range (Q : ℝ →ₗ[ℝ] ℝ)) LinearMap.range_id).trans
      (LinearEquiv.ofTop (kerSubmodule L) hkerSub).symm).toContinuousLinearEquiv
  let K_P : LinearMap.range L →ₗ[ℝ] DomL := 0
  have hN_bdd : Bornology.IsBounded (N '' closure Ω) :=
    ((Metric.isCompact_of_isClosed_isBounded isClosed_closure
      Metric.isBounded_ball.closure).image_of_continuousOn
      (by fun_prop : Continuous N).continuousOn).isBounded
  have hN_comp : IsLCompactOn L Q rfl hQker K_P N Ω :=
    ⟨Q.lipschitzWith.isBounded_image hN_bdd, continuousOn_const,
      (isCompact_singleton (x := (0 : ℝ))).of_isClosed_subset isClosed_closure
        (closure_minimal (by
          rintro _ ⟨_, _, rfl⟩
          exact Set.mem_singleton_of_eq (by simp [rightInvComplComp, K_P])) isClosed_singleton)⟩
  refine ⟨hL_fred, mawhin_continuation_theorem hL_fred rfl hPrange rfl hQker
    (fun y ↦ by
      have hy0 : y.1 = 0 := (Submodule.mem_bot ℝ).mp (hrange ▸ y.2)
      simp [L, K_P, hy0])
    (fun _ ↦ by simp [K_P])
    (fun u ↦ by simp [K_P, P])
    J Metric.isOpen_ball Metric.isBounded_ball (by fun_prop : Continuous N).continuousOn hN_comp
    ?_ ?_ ?_⟩
  · intro lam hlam u hu
    rw [frontier_ball (0 : ℝ) one_ne_zero, Metric.mem_sphere, dist_zero_right,
      Real.norm_eq_abs] at hu
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hu with h1 | h1 <;>
      (simp [L, N, h1, hlam.1.ne']; norm_num)
  · rintro x ⟨_, hx⟩
    rw [frontier_ball (0 : ℝ) one_ne_zero, Metric.mem_sphere, dist_zero_right,
      Real.norm_eq_abs] at hx
    simp only [Q, ContinuousLinearMap.id_apply, N, ne_eq]
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hx with h1 | h1 <;> linarith
  · intro h0
    let fKer : kerSubmodule L → kerSubmodule L :=
      fun z ↦ J ⟨Q (N z), LinearMap.mem_range_self (Q : ℝ →ₗ[ℝ] ℝ) (N z)⟩
    let U : Set (kerSubmodule L) := {z : kerSubmodule L | (z : ℝ) ∈ Ω}
    let H : ℝ → kerSubmodule L → kerSubmodule L := fun μ z ↦ (1 - μ) • z + μ • fKer z
    have hfKer : Continuous fKer :=
      J.continuous.comp (Topology.IsInducing.subtypeVal.continuous_iff.mpr
        (Q.continuous.comp ((by fun_prop : Continuous N).comp continuous_subtype_val)))
    have hH_cont : ContinuousOn (fun p : ℝ × kerSubmodule L ↦ H p.1 p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ closure U) :=
      ((continuousOn_const.sub continuousOn_fst).smul continuousOn_snd).add
        (continuousOn_fst.smul (hfKer.comp continuous_snd).continuousOn)
    have hJval (y : LinearMap.range (Q : ℝ →ₗ[ℝ] ℝ)) : (J y : ℝ) = y.1 := rfl
    have hH_fr : ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ frontier U, H μ z ≠ 0 := by
      intro μ hμ z hz hHz
      have hz_fr : (z : ℝ) ∈ frontier Ω :=
        (continuous_subtype_val (p := (· ∈ kerSubmodule L))).frontier_preimage_subset Ω hz
      rw [frontier_ball (0 : ℝ) one_ne_zero, Metric.mem_sphere, dist_zero_right,
        Real.norm_eq_abs] at hz_fr
      have hval : (1 - μ) * (z : ℝ) + μ * ((z : ℝ) - 1 / 2) = 0 := by
        have hcoe := congrArg Subtype.val hHz
        simp only [H, fKer, Q, N, smul_eq_mul, Submodule.coe_add, Submodule.coe_smul_of_tower,
          hJval, ContinuousLinearMap.id_apply] at hcoe
        exact hcoe
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hz_fr with h1 | h1 <;>
        linarith [hμ.1, hμ.2]
    have hUeq : (Subtype.val ⁻¹' Metric.ball (0 : ℝ) 1 : Set (kerSubmodule L)) =
        Metric.ball (0 : kerSubmodule L) 1 := Set.ext fun z ↦ by
      simp [Metric.mem_ball, dist_zero_right]
    have hhom := brouwerDegreeKer_homotopy (Metric.isOpen_ball.preimage continuous_subtype_val)
      (isBounded_preimage_subtypeVal Metric.isBounded_ball) hH_cont hH_fr
    rw [show H 0 = id from funext fun z ↦ by simp [H],
      show H 1 = fKer from funext fun z ↦ by simp [H],
      hUeq, brouwerDegreeKer_id_ball zero_lt_one] at hhom
    exact one_ne_zero (hhom.trans h0)

end MawhinContinuationTheorem

end Papers.arxiv_1705_02373
