module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. K. Patel, P. R. Patle, L. Budhia,
   D. Gopal, "Coincidence point results involving a generalized class of simulation functions",
   arXiv:1708.05693 (v1), https://arxiv.org/abs/1708.05693. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_1708_05693.CoincidenceTheorems
public import Papers.arxiv_1708_05693.RationalQuasiContractions

/-!
# Concrete Examples, Repaired Counterexamples, and Non-Vacuity Witnesses (`arXiv:1708.05693v1`)

Concrete worked examples from Sections 3–4 of D. K. Patel, P. R. Patle, L. Budhia, and D. Gopal,
*Coincidence point results involving a generalized class of simulation functions*
(`arXiv:1708.05693v1`, `main.tex`), together with formal discrepancy
disproofs, repaired variants, and joint positive-threshold non-vacuity witnesses:

- `ex31F`, `ex31G`, `ex31RepairedF`: interval mappings on $[0, 1]$ illustrating Suzuki type
  $(Z_G, g)$-contraction without $(Z_G, g)$-contraction, formal disproof of
  $f([0, 1]) \subseteq g([0, 1])$ for the printed map `ex31F` (`4/25 ∉ range ex31G`), and full
  verification of Theorems 3.1/3.3/3.5 on `ex31RepairedF`,
- `Ex32Space`, `ex32F`, `ex32G`: six-point $\ell^1$ metric space in $\mathbb{R}^2$ (`PiLp 1`)
  separating Suzuki type generalized $(Z_G, g)$-contractions from both $(Z_G, g)$- and
  generalized $(Z_G, g)$-contractions while yielding unique common fixed point $(0, 0)$,
- `ex41F`, `ex41G`: rational quasi-contraction example on $(-2, 2)$ with discontinuous $g$,
  complete range, unique coincidence point $1/4$, verification under both $G(s, t) = s - t$
  (for the $C_G$-threshold form) and $G(s, t) = s - (s + 1) t$ (satisfying both $C$-class and
  property $C_G^m$ for the modified-$C_G^m$ form), and disproof of unguarded `(4.1)` at
  $(1/4, 1/4)$,
- `posThreshF`, `infPosThreshG`, `connLinearF`, `connLinearG`: joint non-vacuity witnesses across
  positive thresholds $c_G = 1 > 0$, non-constant maps, infinite spaces with $g \neq \mathrm{id}$,
  and connected spaces.

## Main declarations

- `ex31F`, `ex31G`, `isSuzukiZGContractionWith_ex31`,
  `isSuzukiGeneralizedZGContractionWith_ex31`, `not_isZGContraction_ex31`,
  `not_range_ex31F_subset_range_ex31G`: Example 3.1 analysis and range-inclusion disproof.
- `ex31RepairedF`, `range_ex31RepairedF_subset_range_ex31G`,
  `isSuzukiZGContractionWith_ex31Repaired`, `not_isZGContractionWith_ex31Repaired`,
  `existsUnique_common_fixedPt_ex31Repaired`: repaired interval example satisfying all hypotheses
  of Theorems 3.1, 3.3, and 3.5.
- `Ex32Space`, `ex32F`, `ex32G`, `isSuzukiGeneralizedZGContractionWith_ex32`,
  `not_isZGContractionWith_ex32`, `not_isGeneralizedZGContractionWith_ex32`,
  `existsUnique_common_fixedPt_ex32`: Example 3.2 on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`.
- `ex41F`, `ex41G`, `not_continuous_ex41G`, `range_ex41F_subset_range_ex41G`,
  `isComplete_range_ex41G`, `ex41_dist_lt_quasiM_div`,
  `isCClassFunction_mul_add_sub`, `hasModCGProperty_mul_add_sub`,
  `existsUnique_isPointOfCoincidence_ex41`, `not_unrestricted_ex41_at_quarter`: Example 4.1
  analysis, repaired $C_G^m$ witness $s - (s + 1) t$, and unguarded `(4.1)` disproof.
- `posThreshCarrier`, `posThreshF`, `existsUnique_common_fixedPt_posThresh`,
  `infPosThreshCarrier`, `infPosThreshG`, `existsUnique_common_fixedPt_infPosThresh`,
  `connLinearF`, `connLinearG`, `existsUnique_common_fixedPt_connLinear`: joint intended-domain
  non-vacuity witnesses for Theorems 3.1–3.5.

## Source correspondence

- Example 3.1 (`main.tex`, lines 364–382): `ex31F`, `ex31G`, `isSuzukiZGContractionWith_ex31`,
  `isSuzukiGeneralizedZGContractionWith_ex31`, `not_isZGContraction_ex31`,
  `isComplete_range_ex31G`, `areWeaklyCompatible_ex31`, `not_range_ex31F_subset_range_ex31G`,
  `ex31RepairedF`, `existsUnique_common_fixedPt_ex31Repaired`
- Example 3.2 (`main.tex`, lines 384–408): `Ex32Space`, `ex32F`, `ex32G`,
  `isSuzukiGeneralizedZGContractionWith_ex32`, `not_isZGContractionWith_ex32`,
  `not_isGeneralizedZGContractionWith_ex32`, `existsUnique_common_fixedPt_ex32`
- Example 4.1 (`main.tex`, lines 537–550): `ex41F`, `ex41G`, `not_continuous_ex41G`,
  `range_ex41F_subset_range_ex41G`, `isComplete_range_ex41G`, `ex41_dist_lt_quasiM_div`,
  `isCClassFunction_mul_add_sub`, `hasModCGProperty_mul_add_sub`,
  `existsUnique_isPointOfCoincidence_ex41`, `not_unrestricted_ex41_at_quarter`

## Formalization notes

- Example 3.1 (`main.tex`, lines 371, 380) asserts `ex31F` and `ex31G` satisfy all assumptions of
  Theorems 3.1 and 3.3, whereas `4/25 = ex31F (1/2) ∉ Set.range ex31G`
  (`not_range_ex31F_subset_range_ex31G`); `ex31RepairedF` repairs the range condition.
- Example 4.1 (`main.tex`, lines 537–550) selects $G(s, t) = s - t$ and $c_G = 0$, which fails
  property $C_G^m$ (`not_hasModCGProperty_sub_zero`), and relies on the unguarded condition `(4.1)`,
  which fails at $(1/4, 1/4)$ (`not_unrestricted_ex41_at_quarter`); replacing $G$ by
  $G(s, t) = s - (s + 1) t$ with guard $gx \neq gy$ satisfies every hypothesis of Theorem 4.1.
  See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1708_05693

section Example31

open Filter
open scoped Topology

/-- First mapping $f : [0, 1] \to [0, 1]$ from the interval contraction example:
$0$ on $[0, 1/4]$, $1/20$ on $(1/4, 1/2)$, and $4/25$ on $[1/2, 1]$. -/
noncomputable def ex31F (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  if (x : ℝ) ≤ 1 / 4 then ⟨0, by norm_num⟩
  else if (x : ℝ) < 1 / 2 then ⟨1 / 20, by norm_num⟩
  else ⟨4 / 25, by norm_num⟩

/-- Unfolding identity for `ex31F`. -/
lemma ex31F_def :
    ex31F = fun x : Set.Icc (0 : ℝ) 1 ↦
      if (x : ℝ) ≤ 1 / 4 then ⟨0, by norm_num⟩
      else if (x : ℝ) < 1 / 2 then ⟨1 / 20, by norm_num⟩
      else ⟨4 / 25, by norm_num⟩ :=
  rfl

/-- Auxiliary mapping $g : [0, 1] \to [0, 1]$ from the interval contraction example:
$x / 3$ on $[0, 1/4]$, $1/4$ on $(1/4, 1/2)$, and $1/3$ on $[1/2, 1]$. -/
noncomputable def ex31G (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  if (x : ℝ) ≤ 1 / 4 then ⟨(x : ℝ) / 3, by constructor <;> linarith [x.2.1, x.2.2]⟩
  else if (x : ℝ) < 1 / 2 then ⟨1 / 4, by norm_num⟩
  else ⟨1 / 3, by norm_num⟩

/-- Unfolding identity for `ex31G`. -/
lemma ex31G_def :
    ex31G = fun x : Set.Icc (0 : ℝ) 1 ↦
      if (x : ℝ) ≤ 1 / 4 then ⟨(x : ℝ) / 3, by constructor <;> linarith [x.2.1, x.2.2]⟩
      else if (x : ℝ) < 1 / 2 then ⟨1 / 4, by norm_num⟩
      else ⟨1 / 3, by norm_num⟩ :=
  rfl

/-- Repaired interval mapping $f_{\mathrm{rep}} : [0, 1] \to [0, 1]$ agreeing with the
piecewise threshold structure of `ex31F` while mapping into `Set.range ex31G`: $0$ on $[0, 1/4]$,
$1/100$ on $(1/4, 1/2)$, and $1/12$ on $[1/2, 1]$. -/
noncomputable def ex31RepairedF (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  if (x : ℝ) ≤ 1 / 4 then ⟨0, by norm_num⟩
  else if (x : ℝ) < 1 / 2 then ⟨1 / 100, by norm_num⟩
  else ⟨1 / 12, by norm_num⟩

/-- Unfolding identity for `ex31RepairedF`. -/
lemma ex31RepairedF_def :
    ex31RepairedF = fun x : Set.Icc (0 : ℝ) 1 ↦
      if (x : ℝ) ≤ 1 / 4 then ⟨0, by norm_num⟩
      else if (x : ℝ) < 1 / 2 then ⟨1 / 100, by norm_num⟩
      else ⟨1 / 12, by norm_num⟩ :=
  rfl

private lemma ex31G_of_le {x : Set.Icc (0 : ℝ) 1} (hx : (x : ℝ) ≤ 1 / 4) :
    (ex31G x : ℝ) = (x : ℝ) / 3 := by
  rw [ex31G_def]; dsimp only; split_ifs; rfl

private lemma ex31G_of_mid {x : Set.Icc (0 : ℝ) 1} (hx1 : 1 / 4 < (x : ℝ))
    (hx2 : (x : ℝ) < 1 / 2) : (ex31G x : ℝ) = 1 / 4 := by
  rw [ex31G_def]; dsimp only; split_ifs <;> first | rfl | linarith

private lemma ex31G_of_ge {x : Set.Icc (0 : ℝ) 1} (hx : 1 / 2 ≤ (x : ℝ)) :
    (ex31G x : ℝ) = 1 / 3 := by
  rw [ex31G_def]; dsimp only; split_ifs <;> first | rfl | linarith

private lemma ex31F_of_le {x : Set.Icc (0 : ℝ) 1} (hx : (x : ℝ) ≤ 1 / 4) :
    (ex31F x : ℝ) = 0 := by
  rw [ex31F_def]; dsimp only; split_ifs; rfl

private lemma ex31F_of_mid {x : Set.Icc (0 : ℝ) 1} (hx1 : 1 / 4 < (x : ℝ))
    (hx2 : (x : ℝ) < 1 / 2) : (ex31F x : ℝ) = 1 / 20 := by
  rw [ex31F_def]; dsimp only; split_ifs <;> first | rfl | linarith

private lemma ex31F_of_ge {x : Set.Icc (0 : ℝ) 1} (hx : 1 / 2 ≤ (x : ℝ)) :
    (ex31F x : ℝ) = 4 / 25 := by
  rw [ex31F_def]; dsimp only; split_ifs <;> first | rfl | linarith

private lemma ex31RepairedF_of_le {x : Set.Icc (0 : ℝ) 1} (hx : (x : ℝ) ≤ 1 / 4) :
    (ex31RepairedF x : ℝ) = 0 := by
  rw [ex31RepairedF_def]; dsimp only; split_ifs; rfl

private lemma ex31RepairedF_of_mid {x : Set.Icc (0 : ℝ) 1} (hx1 : 1 / 4 < (x : ℝ))
    (hx2 : (x : ℝ) < 1 / 2) : (ex31RepairedF x : ℝ) = 1 / 100 := by
  rw [ex31RepairedF_def]; dsimp only; split_ifs <;> first | rfl | linarith

private lemma ex31RepairedF_of_ge {x : Set.Icc (0 : ℝ) 1} (hx : 1 / 2 ≤ (x : ℝ)) :
    (ex31RepairedF x : ℝ) = 1 / 12 := by
  rw [ex31RepairedF_def]; dsimp only; split_ifs <;> first | rfl | linarith

private lemma ex31_suzukiZG_of_params (F : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 12) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 6)
    (hF1 : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ≤ 1 / 4 → (F x : ℝ) = 0)
    (hF2 : ∀ x : Set.Icc (0 : ℝ) 1, 1 / 4 < (x : ℝ) → (x : ℝ) < 1 / 2 → (F x : ℝ) = a)
    (hF3 : ∀ x : Set.Icc (0 : ℝ) 1, 1 / 2 ≤ (x : ℝ) → (F x : ℝ) = b) :
    IsSuzukiZGContractionWith (fun s t ↦ s - t) 0 (fun t s ↦ (4 / 5) * s - t) F ex31G := by
  rw [isSuzukiZGContractionWith_iff]
  refine ⟨isCGSimulationFunction_sub_zero_iff.mpr (isSimulationFunction_mul_sub (by norm_num)),
    fun x y hne hhalf ↦ ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at hhalf ⊢
  have hgne : (ex31G x : ℝ) ≠ (ex31G y : ℝ) := fun h ↦ hne (Subtype.ext h)
  rcases le_or_gt (x : ℝ) (1 / 4) with hx1 | hx1
  · rw [hF1 x hx1, ex31G_of_le hx1] at hhalf ⊢
    rcases le_or_gt (y : ℝ) (1 / 4) with hy1 | hy1
    · rw [hF1 y hy1, ex31G_of_le hy1]
      simp only [sub_zero, abs_zero]
      positivity
    · rcases lt_or_ge (y : ℝ) (1 / 2) with hy2 | hy2
      · rw [hF2 y hy1 hy2, ex31G_of_mid hy1 hy2]
        rw [zero_sub, abs_neg, abs_of_nonneg ha0, abs_of_neg (by linarith)]
        linarith
      · rw [hF3 y hy2, ex31G_of_ge hy2]
        rw [zero_sub, abs_neg, abs_of_nonneg hb0, abs_of_neg (by linarith)]
        linarith
  · rcases lt_or_ge (x : ℝ) (1 / 2) with hx2 | hx2
    · rw [hF2 x hx1 hx2, ex31G_of_mid hx1 hx2] at hhalf ⊢
      rcases le_or_gt (y : ℝ) (1 / 4) with hy1 | hy1
      · rw [hF1 y hy1, ex31G_of_le hy1]
        rw [sub_zero, abs_of_nonneg ha0, abs_of_pos (by linarith [y.2.1])]
        linarith
      · rcases lt_or_ge (y : ℝ) (1 / 2) with hy2 | hy2
        · exfalso; apply hgne; rw [ex31G_of_mid hx1 hx2, ex31G_of_mid hy1 hy2]
        · exfalso
          rw [ex31G_of_ge hy2] at hhalf
          rw [abs_of_nonneg (by linarith : 0 ≤ 1 / 4 - a), abs_of_neg (by norm_num)] at hhalf
          linarith
    · rw [hF3 x hx2, ex31G_of_ge hx2] at hhalf ⊢
      rcases le_or_gt (y : ℝ) (1 / 4) with hy1 | hy1
      · rw [hF1 y hy1, ex31G_of_le hy1]
        rw [sub_zero, abs_of_nonneg hb0, abs_of_pos (by linarith [y.2.1])]
        linarith
      · rcases lt_or_ge (y : ℝ) (1 / 2) with hy2 | hy2
        · exfalso
          rw [ex31G_of_mid hy1 hy2] at hhalf
          rw [abs_of_nonneg (by linarith : 0 ≤ 1 / 3 - b), abs_of_pos (by norm_num)] at hhalf
          linarith
        · exfalso; apply hgne; rw [ex31G_of_ge hx2, ex31G_of_ge hy2]

private lemma ex31_suzukiGenZG_of_suzukiZG {F : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1}
    (h : IsSuzukiZGContractionWith (fun s t ↦ s - t) 0 (fun t s ↦ (4 / 5) * s - t) F ex31G) :
    IsSuzukiGeneralizedZGContractionWith (fun s t ↦ s - t) 0 (fun t s ↦ (4 / 5) * s - t)
      F ex31G := by
  rw [isSuzukiZGContractionWith_iff] at h
  rw [isSuzukiGeneralizedZGContractionWith_iff]
  refine ⟨h.1, fun x y hne hhalf ↦ ?_⟩
  have hm := dist_le_ciricCoincidenceMax F ex31G x y
  linarith [h.2 x y hne hhalf]

private lemma ex31_coincidence_zero {F : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1}
    {a b : ℝ} (ha1 : a < 1 / 4) (hb1 : b < 1 / 3)
    (hF1 : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ≤ 1 / 4 → (F x : ℝ) = 0)
    (hF2 : ∀ x : Set.Icc (0 : ℝ) 1, 1 / 4 < (x : ℝ) → (x : ℝ) < 1 / 2 → (F x : ℝ) = a)
    (hF3 : ∀ x : Set.Icc (0 : ℝ) 1, 1 / 2 ≤ (x : ℝ) → (F x : ℝ) = b) :
    (∀ x : Set.Icc (0 : ℝ) 1, Function.IsCoincidencePt F ex31G x ↔
      x = ⟨0, by norm_num⟩) ∧ Function.AreWeaklyCompatible F ex31G := by
  have hiff : ∀ x : Set.Icc (0 : ℝ) 1, Function.IsCoincidencePt F ex31G x ↔
      x = ⟨0, by norm_num⟩ := fun x ↦ by
    rw [Function.isCoincidencePt_iff]
    constructor
    · intro h
      have hv := congrArg Subtype.val h
      apply Subtype.ext
      rcases le_or_gt (x : ℝ) (1 / 4) with hx1 | hx1
      · rw [hF1 x hx1, ex31G_of_le hx1] at hv; dsimp; linarith
      · rcases lt_or_ge (x : ℝ) (1 / 2) with hx2 | hx2
        · rw [hF2 x hx1 hx2, ex31G_of_mid hx1 hx2] at hv; linarith
        · rw [hF3 x hx2, ex31G_of_ge hx2] at hv; linarith
    · intro hx0
      rw [hx0]
      exact Subtype.ext (by
        rw [hF1 ⟨0, by norm_num⟩ (by norm_num), ex31G_of_le (by norm_num)]
        norm_num)
  refine ⟨hiff, fun x hx ↦ ?_⟩
  have hx0 := (hiff x).mp hx
  subst hx0
  have hf0 : F ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ :=
    Subtype.ext (hF1 ⟨0, by norm_num⟩ (by norm_num))
  have hg0 : ex31G ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ :=
    Subtype.ext (by rw [ex31G_of_le (by norm_num)]; norm_num)
  rw [hg0, hf0, hg0]

/-- The pair `(ex31F, ex31G)` is a Suzuki type $(Z_G, g)$-contraction with respect to
$\zeta(t, s) = \frac{4}{5} s - t$, $G(s, t) = s - t$, and $c_G = 0$. -/
theorem isSuzukiZGContractionWith_ex31 :
    IsSuzukiZGContractionWith (fun s t ↦ s - t) 0 (fun t s ↦ (4 / 5) * s - t) ex31F ex31G :=
  ex31_suzukiZG_of_params ex31F (a := 1 / 20) (b := 4 / 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ hx ↦ ex31F_of_le hx) (fun _ hx1 hx2 ↦ ex31F_of_mid hx1 hx2)
    (fun _ hx ↦ ex31F_of_ge hx)

/-- The pair `(ex31F, ex31G)` is also a Suzuki type generalized $(Z_G, g)$-contraction with
respect to $\zeta(t, s) = \frac{4}{5} s - t$, $G(s, t) = s - t$, and $c_G = 0$. -/
theorem isSuzukiGeneralizedZGContractionWith_ex31 :
    IsSuzukiGeneralizedZGContractionWith (fun s t ↦ s - t) 0 (fun t s ↦ (4 / 5) * s - t)
      ex31F ex31G :=
  ex31_suzukiGenZG_of_suzukiZG isSuzukiZGContractionWith_ex31

/-- The pair `(ex31F, ex31G)` fails the non-Suzuki $(Z_G, g)$-contraction condition at threshold
$c_G = 0$ for every $C_G$-simulation function $\zeta$ (witnessed at $(3/8, 1/2)$). -/
theorem not_isZGContraction_ex31 :
    ¬ IsZGContraction (fun s t ↦ s - t) 0 ex31F ex31G := by
  rintro ⟨ζ, hζ⟩
  rw [isZGContractionWith_iff] at hζ
  let x : Set.Icc (0 : ℝ) 1 := ⟨3 / 8, by norm_num⟩
  let y : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hgne : ex31G x ≠ ex31G y := fun h ↦ by
    have hv := congrArg Subtype.val h
    rw [ex31G_of_mid (by norm_num) (by norm_num), ex31G_of_ge (by norm_num)] at hv
    norm_num at hv
  have hge := hζ.2 x y hgne
  have hfx : (ex31F x : ℝ) = 1 / 20 := ex31F_of_mid (by norm_num) (by norm_num)
  have hfy : (ex31F y : ℝ) = 4 / 25 := ex31F_of_ge (by norm_num)
  have hd_f : (0 : ℝ) < dist (ex31F x) (ex31F y) := by
    rw [Subtype.dist_eq, Real.dist_eq, hfx, hfy]; norm_num
  have hd_g : (0 : ℝ) < dist (ex31G x) (ex31G y) := dist_pos.mpr hgne
  have hlt := hζ.1.lt_left_of_gt_cG hd_f hd_g hge
  rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq, hfx, hfy,
    ex31G_of_mid (by norm_num) (by norm_num), ex31G_of_ge (by norm_num)] at hlt
  norm_num at hlt

/-- The range of `ex31G` in $[0, 1]$ is complete. -/
theorem isComplete_range_ex31G : IsComplete (Set.range ex31G) := by
  have hpre : Set.range ex31G =
      Subtype.val ⁻¹' (Set.Icc (0 : ℝ) (1 / 12) ∪ {1 / 4, 1 / 3}) := by
    ext z
    simp only [Set.mem_range, Set.mem_preimage, Set.mem_union, Set.mem_Icc,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl⟩
      rcases le_or_gt (x : ℝ) (1 / 4) with hx1 | hx1
      · left; rw [ex31G_of_le hx1]; constructor <;> linarith [x.2.1]
      · rcases lt_or_ge (x : ℝ) (1 / 2) with hx2 | hx2
        · right; left; exact ex31G_of_mid hx1 hx2
        · right; right; exact ex31G_of_ge hx2
    · rintro (⟨hr0, hr1⟩ | hz | hz)
      · exact ⟨⟨3 * (z : ℝ), by linarith, by linarith⟩, Subtype.ext (by
          rw [ex31G_of_le (by dsimp; linarith)]; dsimp; ring)⟩
      · exact ⟨⟨3 / 8, by norm_num⟩, Subtype.ext (by
          rw [ex31G_of_mid (by norm_num) (by norm_num), hz])⟩
      · exact ⟨⟨1 / 2, by norm_num⟩, Subtype.ext (by
          rw [ex31G_of_ge (by norm_num), hz])⟩
  have hclosed : IsClosed (Set.range ex31G) := by
    rw [hpre]
    exact (isClosed_Icc.union
      (((Set.finite_singleton (1 / 3 : ℝ)).insert (1 / 4)).isClosed)).preimage
      continuous_subtype_val
  exact hclosed.isComplete

/-- The pair `(ex31F, ex31G)` has `0` as its unique coincidence point and is weakly compatible. -/
theorem areWeaklyCompatible_ex31 :
    (∀ x : Set.Icc (0 : ℝ) 1, Function.IsCoincidencePt ex31F ex31G x ↔
      x = ⟨0, by norm_num⟩) ∧ Function.AreWeaklyCompatible ex31F ex31G :=
  ex31_coincidence_zero (a := 1 / 20) (b := 4 / 25)
    (by norm_num) (by norm_num)
    (fun _ hx ↦ ex31F_of_le hx) (fun _ hx1 hx2 ↦ ex31F_of_mid hx1 hx2)
    (fun _ hx ↦ ex31F_of_ge hx)

/-- **Formalization note**: the printed map `ex31F` violates `Set.range ex31F ⊆ Set.range ex31G`,
since `4/25 = ex31F (1/2)` lies in `(1/12, 1/4)` and therefore does not belong to
`Set.range ex31G = [0, 1/12] ∪ {1/4, 1/3}`. -/
theorem not_range_ex31F_subset_range_ex31G : ¬ Set.range ex31F ⊆ Set.range ex31G := by
  intro hsub
  have hmem : (⟨4 / 25, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈ Set.range ex31G :=
    hsub ⟨⟨1 / 2, by norm_num⟩, Subtype.ext (ex31F_of_ge (by norm_num))⟩
  rcases hmem with ⟨x, hx⟩
  have hv := congrArg Subtype.val hx
  rcases le_or_gt (x : ℝ) (1 / 4) with hx1 | hx1
  · rw [ex31G_of_le hx1] at hv; norm_num at hv; linarith [x.2.2]
  · rcases lt_or_ge (x : ℝ) (1 / 2) with hx2 | hx2
    · rw [ex31G_of_mid hx1 hx2] at hv; norm_num at hv
    · rw [ex31G_of_ge hx2] at hv; norm_num at hv

/-- The repaired map `ex31RepairedF` satisfies `Set.range ex31RepairedF ⊆ Set.range ex31G`. -/
theorem range_ex31RepairedF_subset_range_ex31G :
    Set.range ex31RepairedF ⊆ Set.range ex31G := by
  rintro y ⟨x, rfl⟩
  rcases le_or_gt (x : ℝ) (1 / 4) with hx1 | hx1
  · exact ⟨⟨0, by norm_num⟩, Subtype.ext (by
      rw [ex31G_of_le (by norm_num), ex31RepairedF_of_le hx1]; norm_num)⟩
  · rcases lt_or_ge (x : ℝ) (1 / 2) with hx2 | hx2
    · exact ⟨⟨3 / 100, by norm_num⟩, Subtype.ext (by
        rw [ex31G_of_le (by dsimp; norm_num), ex31RepairedF_of_mid hx1 hx2]; norm_num)⟩
    · exact ⟨⟨1 / 4, by norm_num⟩, Subtype.ext (by
        rw [ex31G_of_le (by dsimp; norm_num), ex31RepairedF_of_ge hx2]; norm_num)⟩

/-- The repaired interval pair `(ex31RepairedF, ex31G)` is a Suzuki type $(Z_G, g)$-contraction
with respect to $\zeta(t, s) = \frac{4}{5} s - t$, $G(s, t) = s - t$, and $c_G = 0$. -/
theorem isSuzukiZGContractionWith_ex31Repaired :
    IsSuzukiZGContractionWith (fun s t ↦ s - t) 0 (fun t s ↦ (4 / 5) * s - t)
      ex31RepairedF ex31G :=
  ex31_suzukiZG_of_params ex31RepairedF (a := 1 / 100) (b := 1 / 12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ hx ↦ ex31RepairedF_of_le hx) (fun _ hx1 hx2 ↦ ex31RepairedF_of_mid hx1 hx2)
    (fun _ hx ↦ ex31RepairedF_of_ge hx)

/-- The repaired interval pair `(ex31RepairedF, ex31G)` also fails the non-Suzuki
$(Z_G, g)$-contraction condition with respect to $\zeta(t, s) = \frac{4}{5} s - t$ at
$(3/8, 1/2)$. -/
theorem not_isZGContractionWith_ex31Repaired :
    ¬ IsZGContractionWith (fun s t ↦ s - t) 0 (fun t s ↦ (4 / 5) * s - t)
      ex31RepairedF ex31G := by
  intro h
  rw [isZGContractionWith_iff] at h
  let x : Set.Icc (0 : ℝ) 1 := ⟨3 / 8, by norm_num⟩
  let y : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hgne : ex31G x ≠ ex31G y := fun heq ↦ by
    have hv := congrArg Subtype.val heq
    rw [ex31G_of_mid (by norm_num) (by norm_num), ex31G_of_ge (by norm_num)] at hv
    norm_num at hv
  have hge := h.2 x y hgne
  rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
    ex31RepairedF_of_mid (by norm_num) (by norm_num), ex31RepairedF_of_ge (by norm_num),
    ex31G_of_mid (by norm_num) (by norm_num), ex31G_of_ge (by norm_num)] at hge
  norm_num at hge

/-- The repaired interval pair `(ex31RepairedF, ex31G)` satisfies every hypothesis of Theorems 3.1,
3.3, and 3.5 and therefore has `0` as its unique common fixed point. -/
theorem existsUnique_common_fixedPt_ex31Repaired :
    (∃! xStar : Set.Icc (0 : ℝ) 1, Function.IsFixedPt ex31RepairedF xStar ∧
      Function.IsFixedPt ex31G xStar) ∧
      Function.IsFixedPt ex31RepairedF ⟨0, by norm_num⟩ ∧
      Function.IsFixedPt ex31G ⟨0, by norm_num⟩ := by
  have hwc := (ex31_coincidence_zero (F := ex31RepairedF) (a := 1 / 100) (b := 1 / 12)
    (by norm_num) (by norm_num)
    (fun _ hx ↦ ex31RepairedF_of_le hx) (fun _ hx1 hx2 ↦ ex31RepairedF_of_mid hx1 hx2)
    (fun _ hx ↦ ex31RepairedF_of_ge hx)).2
  have huniq := existsUnique_common_fixedPt_of_isSuzukiZGContraction_of_isComplete
    ⟨_, isSuzukiZGContractionWith_ex31Repaired⟩ range_ex31RepairedF_subset_range_ex31G
    (Or.inl isComplete_range_ex31G) hwc
  refine ⟨huniq, Subtype.ext (ex31RepairedF_of_le (by norm_num)),
    Subtype.ext (by rw [ex31G_of_le (by norm_num)]; norm_num)⟩

end Example31

section Example32

/-- Six-point carrier subset of $\mathbb{R}^2$ endowed with the $\ell^1$ metric
(`PiLp 1 (fun _ : Fin 2 ↦ ℝ)`). -/
noncomputable def ex32Carrier : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
  {WithLp.toLp 1 ![0, 0], WithLp.toLp 1 ![3, 3], WithLp.toLp 1 ![4, 0],
   WithLp.toLp 1 ![0, 4], WithLp.toLp 1 ![4, 5], WithLp.toLp 1 ![5, 4]}

/-- Unfolding identity for `ex32Carrier`. -/
lemma ex32Carrier_def :
    ex32Carrier =
      {WithLp.toLp 1 ![0, 0], WithLp.toLp 1 ![3, 3], WithLp.toLp 1 ![4, 0],
       WithLp.toLp 1 ![0, 4], WithLp.toLp 1 ![4, 5], WithLp.toLp 1 ![5, 4]} :=
  rfl

/-- Concrete six-point $\ell^1$ metric subspace of `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`. -/
abbrev Ex32Space : Type := { p : PiLp 1 (fun _ : Fin 2 ↦ ℝ) // p ∈ ex32Carrier }

private noncomputable def ex32P0 : Ex32Space :=
  ⟨WithLp.toLp 1 ![0, 0], by simp [ex32Carrier]⟩

private noncomputable def ex32P1 : Ex32Space :=
  ⟨WithLp.toLp 1 ![3, 3], by simp [ex32Carrier]⟩

private noncomputable def ex32P2 : Ex32Space :=
  ⟨WithLp.toLp 1 ![4, 0], by simp [ex32Carrier]⟩

private noncomputable def ex32P3 : Ex32Space :=
  ⟨WithLp.toLp 1 ![0, 4], by simp [ex32Carrier]⟩

/-- The point `(4, 5)` in `Ex32Space`. -/
noncomputable def ex32P4 : Ex32Space :=
  ⟨WithLp.toLp 1 ![4, 5], by simp [ex32Carrier]⟩

/-- The point `(5, 4)` in `Ex32Space`. -/
noncomputable def ex32P5 : Ex32Space :=
  ⟨WithLp.toLp 1 ![5, 4], by simp [ex32Carrier]⟩

/-- Self-mapping $f : \mathrm{Ex32Space} \to \mathrm{Ex32Space}$ defined coordinatewise by
$(0, 0)$ if $x_1 = x_2$, $(x_1, 0)$ if $x_1 < x_2$, and $(0, x_2)$ if $x_1 > x_2$. -/
noncomputable def ex32F (x : Ex32Space) : Ex32Space :=
  ⟨if x.1 0 = x.1 1 then WithLp.toLp 1 ![0, 0]
   else if x.1 0 < x.1 1 then WithLp.toLp 1 ![x.1 0, 0]
   else WithLp.toLp 1 ![0, x.1 1], by
    have hp := x.2
    simp only [ex32Carrier, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hx | hx | hx | hx | hx | hx <;>
      simp only [hx, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      split_ifs <;> first | (simp [ex32Carrier]; done) | linarith⟩

/-- Unfolding identity for `ex32F`. -/
lemma ex32F_def (x : Ex32Space) :
    (ex32F x : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) =
      if x.1 0 = x.1 1 then WithLp.toLp 1 ![0, 0]
      else if x.1 0 < x.1 1 then WithLp.toLp 1 ![x.1 0, 0]
      else WithLp.toLp 1 ![0, x.1 1] :=
  rfl

/-- Self-mapping $g : \mathrm{Ex32Space} \to \mathrm{Ex32Space}$ sending $(3, 3)$ to $(4, 0)$ and
fixing all other points. -/
noncomputable def ex32G (x : Ex32Space) : Ex32Space :=
  ⟨if x.1 0 = 3 ∧ x.1 1 = 3 then WithLp.toLp 1 ![4, 0] else x.1, by
    have hp := x.2
    simp only [ex32Carrier, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hx | hx | hx | hx | hx | hx <;>
      split_ifs <;> simp [hx, ex32Carrier]⟩

/-- Unfolding identity for `ex32G`. -/
lemma ex32G_def (x : Ex32Space) :
    (ex32G x : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) =
      if x.1 0 = 3 ∧ x.1 1 = 3 then WithLp.toLp 1 ![4, 0] else x.1 :=
  rfl

private lemma ex32Space_cases (x : Ex32Space) :
    x = ex32P0 ∨ x = ex32P1 ∨ x = ex32P2 ∨ x = ex32P3 ∨ x = ex32P4 ∨ x = ex32P5 := by
  rcases x with ⟨p, hp⟩
  simp only [ex32Carrier, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ex32P0, ex32P1, ex32P2, ex32P3,
    ex32P4, ex32P5]

private lemma dist_ex32 (x y : Ex32Space) :
    dist x y = |x.1 0 - y.1 0| + |x.1 1 - y.1 1| := by
  rw [Subtype.dist_eq, PiLp.dist_eq_of_L1]
  simp [Fin.sum_univ_two, Real.dist_eq]

private lemma ex32_vals_f :
    ex32F ex32P0 = ex32P0 ∧ ex32F ex32P1 = ex32P0 ∧ ex32F ex32P2 = ex32P0 ∧
      ex32F ex32P3 = ex32P0 ∧ ex32F ex32P4 = ex32P2 ∧ ex32F ex32P5 = ex32P3 := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_,
    Subtype.ext ?_⟩
  · simp [ex32F, ex32P0]
  · simp [ex32F, ex32P1, ex32P0, PiLp.toLp_apply]
  · simp [ex32F, ex32P2, ex32P0, PiLp.toLp_apply]
  · simp [ex32F, ex32P3, ex32P0, PiLp.toLp_apply]
  · simp [ex32F, ex32P4, ex32P2, PiLp.toLp_apply]; norm_num
  · simp [ex32F, ex32P5, ex32P3, PiLp.toLp_apply]; norm_num

private lemma ex32_vals_g :
    ex32G ex32P0 = ex32P0 ∧ ex32G ex32P1 = ex32P2 ∧ ex32G ex32P2 = ex32P2 ∧
      ex32G ex32P3 = ex32P3 ∧ ex32G ex32P4 = ex32P4 ∧ ex32G ex32P5 = ex32P5 := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_,
    Subtype.ext ?_⟩
  · simp [ex32G, ex32P0, PiLp.toLp_apply]
  · simp [ex32G, ex32P1, ex32P2, PiLp.toLp_apply]
  · simp [ex32G, ex32P2, PiLp.toLp_apply]
  · simp [ex32G, ex32P3, PiLp.toLp_apply]
  · simp [ex32G, ex32P4, PiLp.toLp_apply]
  · simp [ex32G, ex32P5, PiLp.toLp_apply]

/-- The range of `ex32F` is contained in the range of `ex32G`. -/
theorem range_ex32F_subset_range_ex32G : Set.range ex32F ⊆ Set.range ex32G := by
  rintro _ ⟨x, rfl⟩
  rcases ex32Space_cases x with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨ex32P0, by rw [ex32_vals_f.1, ex32_vals_g.1]⟩
  · exact ⟨ex32P0, by rw [ex32_vals_f.2.1, ex32_vals_g.1]⟩
  · exact ⟨ex32P0, by rw [ex32_vals_f.2.2.1, ex32_vals_g.1]⟩
  · exact ⟨ex32P0, by rw [ex32_vals_f.2.2.2.1, ex32_vals_g.1]⟩
  · exact ⟨ex32P2, by rw [ex32_vals_f.2.2.2.2.1, ex32_vals_g.2.2.1]⟩
  · exact ⟨ex32P3, by rw [ex32_vals_f.2.2.2.2.2, ex32_vals_g.2.2.2.1]⟩

/-- The range of `ex32G` is finite and hence complete. -/
theorem isComplete_range_ex32G : IsComplete (Set.range ex32G) := by
  have hsub : Set.range ex32G ⊆ {ex32P0, ex32P1, ex32P2, ex32P3, ex32P4, ex32P5} := fun x _ ↦ by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using ex32Space_cases x
  have hfin : (Set.range ex32G).Finite :=
    (((((Set.finite_singleton ex32P5).insert ex32P4).insert ex32P3).insert ex32P2).insert
      ex32P1).insert ex32P0 |>.subset hsub
  exact hfin.isCompact.isComplete

private lemma ex32F_eq_p0_or (u : Ex32Space) :
    ex32F u = ex32P0 ∨ u = ex32P4 ∨ u = ex32P5 := by
  rcases ex32Space_cases u with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ex32_vals_f.1
  · exact Or.inl ex32_vals_f.2.1
  · exact Or.inl ex32_vals_f.2.2.1
  · exact Or.inl ex32_vals_f.2.2.2.1
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The pair `(ex32F, ex32G)` on `Ex32Space` is a Suzuki type generalized $(Z_G, g)$-contraction
with respect to $\zeta(t, s) = \frac{4}{5} s - t$, $G(s, t) = s - t$, and $c_G = 0$. -/
theorem isSuzukiGeneralizedZGContractionWith_ex32 :
    IsSuzukiGeneralizedZGContractionWith (fun s t ↦ s - t) 0 (fun t s ↦ (4 / 5) * s - t)
      ex32F ex32G := by
  rw [isSuzukiGeneralizedZGContractionWith_iff]
  refine ⟨isCGSimulationFunction_sub_zero_iff.mpr (isSimulationFunction_mul_sub (by norm_num)),
    fun x y hne hhalf ↦ ?_⟩
  have h_p4_gf : dist (ex32G ex32P4) (ex32F ex32P4) = 5 := by
    rw [ex32_vals_g.2.2.2.2.1, ex32_vals_f.2.2.2.2.1, dist_ex32]
    simp [ex32P4, ex32P2, PiLp.toLp_apply]
  have h_p5_gf : dist (ex32G ex32P5) (ex32F ex32P5) = 5 := by
    rw [ex32_vals_g.2.2.2.2.2, ex32_vals_f.2.2.2.2.2, dist_ex32]
    simp [ex32P5, ex32P3, PiLp.toLp_apply]
  have h_p0_p2 : dist ex32P0 ex32P2 = 4 := by
    rw [dist_ex32]; simp [ex32P0, ex32P2, PiLp.toLp_apply]
  have h_p0_p3 : dist ex32P0 ex32P3 = 4 := by
    rw [dist_ex32]; simp [ex32P0, ex32P3, PiLp.toLp_apply]
  have h_p4_p5 : dist ex32P4 ex32P5 = 2 := by
    rw [dist_ex32]; simp [ex32P4, ex32P5, PiLp.toLp_apply]; norm_num
  have hleft : ∀ u v : Ex32Space, ex32F u = ex32P0 → (v = ex32P4 ∨ v = ex32P5) →
      0 ≤ (4 / 5 : ℝ) * ciricCoincidenceMax ex32F ex32G u v - dist (ex32F u) (ex32F v) := by
    intro u v hu hv
    rw [hu]
    rcases hv with rfl | rfl
    · have hm := dist_right_le_ciricCoincidenceMax ex32F ex32G u ex32P4
      rw [ex32_vals_f.2.2.2.2.1, h_p0_p2]; linarith [h_p4_gf]
    · have hm := dist_right_le_ciricCoincidenceMax ex32F ex32G u ex32P5
      rw [ex32_vals_f.2.2.2.2.2, h_p0_p3]; linarith [h_p5_gf]
  rcases ex32F_eq_p0_or x with hfx | rfl | rfl
  · rcases ex32F_eq_p0_or y with hfy | rfl | rfl
    · rw [hfx, hfy, dist_self]; linarith [ciricCoincidenceMax_nonneg ex32F ex32G x y]
    · exact hleft x ex32P4 hfx (Or.inl rfl)
    · exact hleft x ex32P5 hfx (Or.inr rfl)
  · rcases ex32F_eq_p0_or y with hfy | rfl | rfl
    · rw [ciricCoincidenceMax_comm, dist_comm]; exact hleft y ex32P4 hfy (Or.inl rfl)
    · exact False.elim (hne rfl)
    · exfalso; rw [h_p4_gf, ex32_vals_g.2.2.2.2.1, ex32_vals_g.2.2.2.2.2, h_p4_p5] at hhalf
      linarith
  · rcases ex32F_eq_p0_or y with hfy | rfl | rfl
    · rw [ciricCoincidenceMax_comm, dist_comm]; exact hleft y ex32P5 hfy (Or.inr rfl)
    · exfalso
      rw [h_p5_gf, ex32_vals_g.2.2.2.2.1, ex32_vals_g.2.2.2.2.2, dist_comm, h_p4_p5] at hhalf
      linarith
    · exact False.elim (hne rfl)

/-- The pair `(ex32F, ex32G)` fails the non-Suzuki $(Z_G, g)$-contraction condition with respect
to $\zeta(t, s) = \frac{4}{5} s - t$ at `(ex32P4, ex32P5)`. -/
theorem not_isZGContractionWith_ex32 :
    ¬ IsZGContractionWith (fun s t ↦ s - t) 0 (fun t s ↦ (4 / 5) * s - t) ex32F ex32G := by
  intro h
  rw [isZGContractionWith_iff] at h
  have hgne : ex32G ex32P4 ≠ ex32G ex32P5 := by
    rw [ex32_vals_g.2.2.2.2.1, ex32_vals_g.2.2.2.2.2]
    intro heq
    have h0 := congrArg (fun p : Ex32Space ↦ p.1 0) heq
    simp [ex32P4, ex32P5, PiLp.toLp_apply] at h0
  have hge := h.2 ex32P4 ex32P5 hgne
  rw [ex32_vals_f.2.2.2.2.1, ex32_vals_f.2.2.2.2.2, ex32_vals_g.2.2.2.2.1,
    ex32_vals_g.2.2.2.2.2, dist_ex32, dist_ex32] at hge
  simp [ex32P2, ex32P3, ex32P4, ex32P5, PiLp.toLp_apply] at hge
  norm_num at hge

/-- The pair `(ex32F, ex32G)` also fails the non-Suzuki generalized $(Z_G, g)$-contraction
condition with respect to $\zeta(t, s) = \frac{4}{5} s - t$ at `(ex32P4, ex32P5)`. -/
theorem not_isGeneralizedZGContractionWith_ex32 :
    ¬ IsGeneralizedZGContractionWith (fun s t ↦ s - t) 0 (fun t s ↦ (4 / 5) * s - t)
      ex32F ex32G := by
  intro h
  rw [isGeneralizedZGContractionWith_iff] at h
  have hgne : ex32G ex32P4 ≠ ex32G ex32P5 := by
    rw [ex32_vals_g.2.2.2.2.1, ex32_vals_g.2.2.2.2.2]
    intro heq
    have h0 := congrArg (fun p : Ex32Space ↦ p.1 0) heq
    simp [ex32P4, ex32P5, PiLp.toLp_apply] at h0
  have hge := h.2 ex32P4 ex32P5 hgne
  have hm_eq : ciricCoincidenceMax ex32F ex32G ex32P4 ex32P5 = 5 := by
    refine le_antisymm (ciricCoincidenceMax_le_iff.mpr ⟨?_, ?_, ?_, ?_⟩) ?_
    · rw [ex32_vals_g.2.2.2.2.1, ex32_vals_g.2.2.2.2.2, dist_ex32]
      simp [ex32P4, ex32P5, PiLp.toLp_apply]; norm_num
    · rw [ex32_vals_g.2.2.2.2.1, ex32_vals_f.2.2.2.2.1, dist_ex32]
      simp [ex32P4, ex32P2, PiLp.toLp_apply]
    · rw [ex32_vals_g.2.2.2.2.2, ex32_vals_f.2.2.2.2.2, dist_ex32]
      simp [ex32P5, ex32P3, PiLp.toLp_apply]
    · rw [ex32_vals_g.2.2.2.2.1, ex32_vals_g.2.2.2.2.2, ex32_vals_f.2.2.2.2.1,
        ex32_vals_f.2.2.2.2.2, dist_ex32, dist_ex32]
      simp [ex32P4, ex32P5, ex32P2, ex32P3, PiLp.toLp_apply]; norm_num
    · have h5 : dist (ex32G ex32P4) (ex32F ex32P4) ≤
          ciricCoincidenceMax ex32F ex32G ex32P4 ex32P5 :=
        dist_left_le_ciricCoincidenceMax ex32F ex32G ex32P4 ex32P5
      have hd5 : dist (ex32G ex32P4) (ex32F ex32P4) = 5 := by
        rw [ex32_vals_g.2.2.2.2.1, ex32_vals_f.2.2.2.2.1, dist_ex32]
        simp [ex32P4, ex32P2, PiLp.toLp_apply]
      linarith
  have hd_f : dist (ex32F ex32P4) (ex32F ex32P5) = 8 := by
    rw [ex32_vals_f.2.2.2.2.1, ex32_vals_f.2.2.2.2.2, dist_ex32]
    simp [ex32P2, ex32P3, PiLp.toLp_apply]; norm_num
  rw [hm_eq, hd_f] at hge
  norm_num at hge

/-- The pair `(ex32F, ex32G)` is weakly compatible and admits `(0, 0)` as its unique common
fixed point via Theorem 3.5. -/
theorem existsUnique_common_fixedPt_ex32 :
    Function.AreWeaklyCompatible ex32F ex32G ∧
      (∃! xStar : Ex32Space, Function.IsFixedPt ex32F xStar ∧ Function.IsFixedPt ex32G xStar) ∧
      Function.IsFixedPt ex32F ⟨WithLp.toLp 1 ![0, 0], by simp [ex32Carrier]⟩ ∧
      Function.IsFixedPt ex32G ⟨WithLp.toLp 1 ![0, 0], by simp [ex32Carrier]⟩ := by
  have hwc : Function.AreWeaklyCompatible ex32F ex32G := fun x hx ↦ by
    rw [Function.isCoincidencePt_iff] at hx
    rcases ex32Space_cases x with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [ex32_vals_f.1, ex32_vals_g.1]
    · exfalso
      have h0 := congrArg (fun p : Ex32Space ↦ p.1 0) hx
      rw [ex32_vals_f.2.1, ex32_vals_g.2.1] at h0
      simp [ex32P0, ex32P2, PiLp.toLp_apply] at h0
    · exfalso
      have h0 := congrArg (fun p : Ex32Space ↦ p.1 0) hx
      rw [ex32_vals_f.2.2.1, ex32_vals_g.2.2.1] at h0
      simp [ex32P0, ex32P2, PiLp.toLp_apply] at h0
    · exfalso
      have h1 := congrArg (fun p : Ex32Space ↦ p.1 1) hx
      rw [ex32_vals_f.2.2.2.1, ex32_vals_g.2.2.2.1] at h1
      simp [ex32P0, ex32P3, PiLp.toLp_apply] at h1
    · exfalso
      have h1 := congrArg (fun p : Ex32Space ↦ p.1 1) hx
      rw [ex32_vals_f.2.2.2.2.1, ex32_vals_g.2.2.2.2.1] at h1
      simp [ex32P2, ex32P4, PiLp.toLp_apply] at h1
    · exfalso
      have h0 := congrArg (fun p : Ex32Space ↦ p.1 0) hx
      rw [ex32_vals_f.2.2.2.2.2, ex32_vals_g.2.2.2.2.2] at h0
      simp [ex32P3, ex32P5, PiLp.toLp_apply] at h0
  have : Nonempty Ex32Space := ⟨ex32P0⟩
  have huniq := existsUnique_common_fixedPt_of_isSuzukiGeneralizedZGContraction_of_isComplete
    ⟨_, isSuzukiGeneralizedZGContractionWith_ex32⟩ range_ex32F_subset_range_ex32G
    (Or.inl isComplete_range_ex32G) hwc
  exact ⟨hwc, huniq, ex32_vals_f.1, ex32_vals_g.1⟩

end Example32

section Example41

open Filter
open scoped Topology

/-- First mapping $f : (-2, 2) \to (-2, 2)$ from the rational quasi-contraction example. -/
noncomputable def ex41F (x : Set.Ioo (-2 : ℝ) 2) : Set.Ioo (-2 : ℝ) 2 :=
  if (x : ℝ) < -1 then ⟨0, by norm_num⟩
  else if (x : ℝ) < 0 then ⟨(1 + (x : ℝ)) / 3, by constructor <;> linarith [x.2.1, x.2.2]⟩
  else if (x : ℝ) ≤ 1 then ⟨(1 - (x : ℝ)) / 3, by constructor <;> linarith [x.2.1, x.2.2]⟩
  else ⟨0, by norm_num⟩

/-- Unfolding identity for `ex41F`. -/
lemma ex41F_def :
    ex41F = fun x : Set.Ioo (-2 : ℝ) 2 ↦
      if (x : ℝ) < -1 then ⟨0, by norm_num⟩
      else if (x : ℝ) < 0 then ⟨(1 + (x : ℝ)) / 3, by constructor <;> linarith [x.2.1, x.2.2]⟩
      else if (x : ℝ) ≤ 1 then ⟨(1 - (x : ℝ)) / 3, by constructor <;> linarith [x.2.1, x.2.2]⟩
      else ⟨0, by norm_num⟩ :=
  rfl

/-- Auxiliary discontinuous mapping $g : (-2, 2) \to (-2, 2)$ from the rational quasi-contraction
example. -/
noncomputable def ex41G (x : Set.Ioo (-2 : ℝ) 2) : Set.Ioo (-2 : ℝ) 2 :=
  if (x : ℝ) ≤ -1 then ⟨1, by norm_num⟩
  else if (x : ℝ) < 1 then x
  else ⟨-1, by norm_num⟩

/-- Unfolding identity for `ex41G`. -/
lemma ex41G_def :
    ex41G = fun x : Set.Ioo (-2 : ℝ) 2 ↦
      if (x : ℝ) ≤ -1 then ⟨1, by norm_num⟩
      else if (x : ℝ) < 1 then x
      else ⟨-1, by norm_num⟩ :=
  rfl

private lemma ex41F_r1 {x : Set.Ioo (-2 : ℝ) 2} (hx : (x : ℝ) ≤ -1) : (ex41F x : ℝ) = 0 := by
  rw [ex41F_def]; dsimp only; split_ifs <;> first | rfl | linarith

private lemma ex41F_r2 {x : Set.Ioo (-2 : ℝ) 2} (hx1 : -1 < (x : ℝ)) (hx2 : (x : ℝ) < 0) :
    (ex41F x : ℝ) = (1 + (x : ℝ)) / 3 := by
  rw [ex41F_def]; dsimp only; split_ifs <;> first | rfl | linarith

private lemma ex41F_r3 {x : Set.Ioo (-2 : ℝ) 2} (hx1 : 0 ≤ (x : ℝ)) (hx2 : (x : ℝ) < 1) :
    (ex41F x : ℝ) = (1 - (x : ℝ)) / 3 := by
  rw [ex41F_def]; dsimp only; split_ifs <;> first | rfl | linarith

private lemma ex41F_r4 {x : Set.Ioo (-2 : ℝ) 2} (hx : 1 ≤ (x : ℝ)) : (ex41F x : ℝ) = 0 := by
  rw [ex41F_def]; dsimp only; split_ifs <;> first | rfl | linarith

private lemma ex41G_r1 {x : Set.Ioo (-2 : ℝ) 2} (hx : (x : ℝ) ≤ -1) : (ex41G x : ℝ) = 1 := by
  rw [ex41G_def]; dsimp only; split_ifs; rfl

private lemma ex41G_r23 {x : Set.Ioo (-2 : ℝ) 2} (hx1 : -1 < (x : ℝ)) (hx2 : (x : ℝ) < 1) :
    (ex41G x : ℝ) = (x : ℝ) := by
  rw [ex41G_def]; dsimp only; split_ifs <;> first | rfl | linarith

private lemma ex41G_r4 {x : Set.Ioo (-2 : ℝ) 2} (hx : 1 ≤ (x : ℝ)) : (ex41G x : ℝ) = -1 := by
  rw [ex41G_def]; dsimp only; split_ifs <;> first | rfl | linarith

/-- The auxiliary map `ex41G` is discontinuous on $(-2, 2)$ (jumping from $1$ to $-1$ at $1$). -/
theorem not_continuous_ex41G : ¬ Continuous ex41G := by
  intro hcont
  let seq : ℕ → Set.Ioo (-2 : ℝ) 2 := fun n ↦
    ⟨1 - 1 / ((n : ℝ) + 2), by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num)
          (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
      constructor <;> linarith⟩
  let lim : Set.Ioo (-2 : ℝ) 2 := ⟨1, by norm_num⟩
  have hseq_lim : Tendsto seq atTop (𝓝 lim) := by
    rw [tendsto_subtype_rng]
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq, lim] using tendsto_const_nhds.sub hinv
  have hcomp : Tendsto (fun n ↦ (ex41G (seq n) : ℝ)) atTop (𝓝 (ex41G lim : ℝ)) :=
    (continuous_subtype_val.comp hcont).tendsto lim |>.comp hseq_lim
  have hval : (fun n : ℕ ↦ (ex41G (seq n) : ℝ)) =
      fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2) := funext fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num)
        (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    have hseqn : (seq n : ℝ) = 1 - 1 / ((n : ℝ) + 2) := rfl
    rw [← hseqn]
    exact ex41G_r23 (by linarith) (by linarith)
  have hval_lim : Tendsto (fun n ↦ (ex41G (seq n) : ℝ)) atTop (𝓝 1) := by
    rw [hval]
    exact (continuous_subtype_val.tendsto lim).comp hseq_lim
  have heq := tendsto_nhds_unique hcomp hval_lim
  rw [ex41G_r4 (by dsimp [lim]; norm_num)] at heq
  norm_num at heq

/-- The range of `ex41F` is contained in the range of `ex41G`. -/
theorem range_ex41F_subset_range_ex41G : Set.range ex41F ⊆ Set.range ex41G := by
  rintro _ ⟨x, rfl⟩
  have hmem : -1 < (ex41F x : ℝ) ∧ (ex41F x : ℝ) < 1 := by
    rcases le_or_gt (x : ℝ) (-1) with hx1 | hx1
    · rw [ex41F_r1 hx1]; norm_num
    · rcases lt_or_ge (x : ℝ) 0 with hx2 | hx2
      · rw [ex41F_r2 hx1 hx2]; constructor <;> linarith
      · rcases lt_or_ge (x : ℝ) 1 with hx3 | hx3
        · rw [ex41F_r3 hx2 hx3]; constructor <;> linarith
        · rw [ex41F_r4 hx3]; norm_num
  refine ⟨⟨(ex41F x : ℝ), by linarith [hmem.1], by linarith [hmem.2]⟩, Subtype.ext ?_⟩
  exact ex41G_r23 hmem.1 hmem.2

/-- The range of `ex41G` in $(-2, 2)$ is $[-1, 1]$ and hence complete. -/
theorem isComplete_range_ex41G : IsComplete (Set.range ex41G) := by
  let ι : Set.Icc (-1 : ℝ) 1 → Set.Ioo (-2 : ℝ) 2 := fun t ↦
    ⟨t.1, by constructor <;> linarith [t.2.1, t.2.2]⟩
  have hι_cont : Continuous ι := Continuous.subtype_mk continuous_subtype_val _
  have : CompactSpace (Set.Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have himg : Set.range ex41G = ι '' Set.univ := by
    ext z
    simp only [Set.mem_range, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      have hbd : (ex41G x : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
        rcases le_or_gt (x : ℝ) (-1) with hx1 | hx1
        · rw [ex41G_r1 hx1]; norm_num
        · rcases lt_or_ge (x : ℝ) 1 with hx2 | hx2
          · rw [ex41G_r23 hx1 hx2]; constructor <;> linarith
          · rw [ex41G_r4 hx2]; norm_num
      exact ⟨⟨(ex41G x : ℝ), hbd⟩, rfl⟩
    · rintro ⟨⟨r, hr1, hr2⟩, rfl⟩
      rcases eq_or_lt_of_le hr1 with rfl | hgt1
      · exact ⟨⟨3 / 2, by norm_num⟩, Subtype.ext (ex41G_r4 (by norm_num))⟩
      · rcases eq_or_lt_of_le hr2 with rfl | hlt1
        · exact ⟨⟨-3 / 2, by norm_num⟩, Subtype.ext (ex41G_r1 (by norm_num))⟩
        · exact ⟨⟨r, by linarith, by linarith⟩, Subtype.ext (ex41G_r23 hgt1 hlt1)⟩
  rw [himg]
  exact (isCompact_univ.image hι_cont).isComplete

private lemma div_one_add_mono {L m : ℝ} (hL : 0 ≤ L) (hLm : L ≤ m) :
    L / (L + 1) ≤ m / (m + 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma ex41_dist_lt_of_le {x y : Set.Ioo (-2 : ℝ) 2} (hxy : (x : ℝ) ≤ (y : ℝ))
    (hne : ex41G x ≠ ex41G y) :
    dist (ex41F x) (ex41F y) <
      quasiM ex41F ex41G x y / (quasiM ex41F ex41G x y + 1) := by
  have hgne : (ex41G x : ℝ) ≠ (ex41G y : ℝ) := fun h ↦ hne (Subtype.ext h)
  have hm_pos : 0 < quasiM ex41F ex41G x y :=
    lt_of_lt_of_le (dist_pos.mpr hne) (dist_le_quasiM ex41F ex41G x y)
  rcases le_or_gt (x : ℝ) (-1) with hx1 | hx1
  · rcases le_or_gt (y : ℝ) (-1) with hy1 | hy1
    · exfalso; apply hgne; rw [ex41G_r1 hx1, ex41G_r1 hy1]
    · rcases lt_or_ge (y : ℝ) 0 with hy2 | hy2
      · have hd_g : 1 ≤ quasiM ex41F ex41G x y := by
          have h := dist_le_quasiM ex41F ex41G x y
          rw [Subtype.dist_eq, Real.dist_eq, ex41G_r1 hx1, ex41G_r23 hy1 (by linarith),
            abs_of_pos (by linarith)] at h
          linarith
        have ht : dist (ex41F x) (ex41F y) ≤ 1 / 3 := by
          rw [Subtype.dist_eq, Real.dist_eq, ex41F_r1 hx1, ex41F_r2 hy1 hy2, zero_sub, abs_neg,
            abs_of_pos (by linarith)]
          linarith
        linarith [div_one_add_mono zero_le_one hd_g]
      · rcases lt_or_ge (y : ℝ) 1 with hy3 | hy3
        · have hd_gx_fx : 1 ≤ quasiM ex41F ex41G x y := by
            have h := dist_left_le_quasiM ex41F ex41G x y
            rw [Subtype.dist_eq, Real.dist_eq, ex41G_r1 hx1, ex41F_r1 hx1] at h
            simpa using h
          have ht : dist (ex41F x) (ex41F y) ≤ 1 / 3 := by
            rw [Subtype.dist_eq, Real.dist_eq, ex41F_r1 hx1, ex41F_r3 hy2 hy3, zero_sub, abs_neg,
              abs_of_nonneg (by linarith)]
            linarith
          linarith [div_one_add_mono zero_le_one hd_gx_fx]
        · have ht : dist (ex41F x) (ex41F y) = 0 := by
            rw [Subtype.dist_eq, Real.dist_eq, ex41F_r1 hx1, ex41F_r4 hy3, sub_self, abs_zero]
          rw [ht]
          exact div_pos hm_pos (by linarith)
  · rcases lt_or_ge (x : ℝ) 0 with hx2 | hx2
    · rcases lt_or_ge (y : ℝ) 0 with hy2 | hy2
      · have hxy_pos : 0 < (y : ℝ) - (x : ℝ) := sub_pos.mpr (lt_of_le_of_ne hxy fun h ↦
          hgne (by rw [ex41G_r23 hx1 (by linarith), ex41G_r23 (by linarith) (by linarith), h]))
        have hxy_lt : (y : ℝ) - (x : ℝ) < 1 := by linarith
        have hm_ge : (y : ℝ) - (x : ℝ) ≤ quasiM ex41F ex41G x y := by
          have h := dist_le_quasiM ex41F ex41G x y
          rw [Subtype.dist_eq, Real.dist_eq, ex41G_r23 hx1 (by linarith),
            ex41G_r23 (by linarith) (by linarith), abs_of_neg (by linarith)] at h
          linarith
        have h_lt_rat : ((y : ℝ) - (x : ℝ)) / 3 <
            ((y : ℝ) - (x : ℝ)) / ((y : ℝ) - (x : ℝ) + 1) :=
          div_lt_div_of_pos_left hxy_pos (by linarith) (by linarith)
        have ht : dist (ex41F x) (ex41F y) = ((y : ℝ) - (x : ℝ)) / 3 := by
          rw [Subtype.dist_eq, Real.dist_eq, ex41F_r2 hx1 hx2,
            ex41F_r2 (by linarith) hy2]
          rw [show (1 + (x : ℝ)) / 3 - (1 + (y : ℝ)) / 3 = -(((y : ℝ) - (x : ℝ)) / 3) by ring,
            abs_neg, abs_of_pos (by positivity)]
        rw [ht]
        exact lt_of_lt_of_le h_lt_rat (div_one_add_mono hxy_pos.le hm_ge)
      · rcases lt_or_ge (y : ℝ) 1 with hy3 | hy3
        · have ht_eq : dist (ex41F x) (ex41F y) = |(x : ℝ) + (y : ℝ)| / 3 := by
            rw [Subtype.dist_eq, Real.dist_eq, ex41F_r2 hx1 hx2, ex41F_r3 hy2 hy3]
            rw [show (1 + (x : ℝ)) / 3 - (1 - (y : ℝ)) / 3 = ((x : ℝ) + (y : ℝ)) / 3 by ring,
              abs_div, show |(3 : ℝ)| = 3 by norm_num]
          have h_third : 1 / 3 < quasiM ex41F ex41G x y := by
            have h := dist_left_le_quasiM ex41F ex41G x y
            rw [Subtype.dist_eq, Real.dist_eq, ex41G_r23 hx1 (by linarith), ex41F_r2 hx1 hx2,
              abs_of_neg (by linarith)] at h
            linarith
          rcases le_or_gt (3 / 4 : ℝ) ((x : ℝ) + (y : ℝ)) with hbig | hlt_hi
          · have hm_ge : (3 / 4 : ℝ) ≤ quasiM ex41F ex41G x y := by
              have h := dist_le_quasiM ex41F ex41G x y
              rw [Subtype.dist_eq, Real.dist_eq, ex41G_r23 hx1 (by linarith),
                ex41G_r23 (by linarith) hy3, abs_of_neg (by linarith)] at h
              linarith
            have ht_lt : dist (ex41F x) (ex41F y) < 1 / 3 := by
              rw [ht_eq, abs_of_nonneg (by linarith)]; linarith
            linarith [div_one_add_mono (by norm_num) hm_ge]
          · rcases le_or_gt ((x : ℝ) + (y : ℝ)) (-3 / 4) with hsmall | hlt_lo
            · have hm_ge : (3 / 4 : ℝ) ≤ quasiM ex41F ex41G x y := by
                have h := dist_left_le_quasiM ex41F ex41G x y
                rw [Subtype.dist_eq, Real.dist_eq, ex41G_r23 hx1 (by linarith),
                  ex41F_r2 hx1 hx2, abs_of_neg (by linarith)] at h
                linarith
              have ht_lt : dist (ex41F x) (ex41F y) < 1 / 3 := by
                rw [ht_eq, abs_of_neg (by linarith)]; linarith
              linarith [div_one_add_mono (by norm_num) hm_ge]
            · have ht_lt : dist (ex41F x) (ex41F y) < 1 / 4 := by
                rw [ht_eq, div_lt_iff₀ (by norm_num), abs_lt]
                constructor <;> linarith
              have hm_strict : (1 / 4 : ℝ) <
                  quasiM ex41F ex41G x y / (quasiM ex41F ex41G x y + 1) := by
                rw [lt_div_iff₀ (by linarith)]; linarith
              exact lt_trans ht_lt hm_strict
        · have hm_ge : 1 ≤ quasiM ex41F ex41G x y := by
            have h := dist_right_le_quasiM ex41F ex41G x y
            rw [Subtype.dist_eq, Real.dist_eq, ex41G_r4 hy3, ex41F_r4 hy3] at h
            simpa using h
          have ht : dist (ex41F x) (ex41F y) ≤ 1 / 3 := by
            rw [Subtype.dist_eq, Real.dist_eq, ex41F_r2 hx1 hx2, ex41F_r4 hy3, sub_zero,
              abs_of_pos (by linarith)]
            linarith
          linarith [div_one_add_mono zero_le_one hm_ge]
    · rcases lt_or_ge (x : ℝ) 1 with hx3 | hx3
      · rcases lt_or_ge (y : ℝ) 1 with hy3 | hy3
        · have hxy_pos : 0 < (y : ℝ) - (x : ℝ) := sub_pos.mpr (lt_of_le_of_ne hxy fun h ↦
            hgne (by rw [ex41G_r23 (by linarith) hx3, ex41G_r23 (by linarith) hy3, h]))
          have hxy_lt : (y : ℝ) - (x : ℝ) < 1 := by linarith
          have hm_ge : (y : ℝ) - (x : ℝ) ≤ quasiM ex41F ex41G x y := by
            have h := dist_le_quasiM ex41F ex41G x y
            rw [Subtype.dist_eq, Real.dist_eq, ex41G_r23 (by linarith) hx3,
              ex41G_r23 (by linarith) hy3, abs_of_neg (by linarith)] at h
            linarith
          have h_lt_rat : ((y : ℝ) - (x : ℝ)) / 3 <
              ((y : ℝ) - (x : ℝ)) / ((y : ℝ) - (x : ℝ) + 1) :=
            div_lt_div_of_pos_left hxy_pos (by linarith) (by linarith)
          have ht : dist (ex41F x) (ex41F y) = ((y : ℝ) - (x : ℝ)) / 3 := by
            rw [Subtype.dist_eq, Real.dist_eq, ex41F_r3 hx2 hx3,
              ex41F_r3 (by linarith) hy3]
            rw [show (1 - (x : ℝ)) / 3 - (1 - (y : ℝ)) / 3 = ((y : ℝ) - (x : ℝ)) / 3 by ring,
              abs_of_pos (by positivity)]
          rw [ht]
          exact lt_of_lt_of_le h_lt_rat (div_one_add_mono hxy_pos.le hm_ge)
        · have hm_ge : 1 ≤ quasiM ex41F ex41G x y := by
            have h := dist_right_le_quasiM ex41F ex41G x y
            rw [Subtype.dist_eq, Real.dist_eq, ex41G_r4 hy3, ex41F_r4 hy3] at h
            simpa using h
          have ht : dist (ex41F x) (ex41F y) ≤ 1 / 3 := by
            rw [Subtype.dist_eq, Real.dist_eq, ex41F_r3 hx2 hx3, ex41F_r4 hy3, sub_zero,
              abs_of_nonneg (by linarith)]
            linarith
          linarith [div_one_add_mono zero_le_one hm_ge]
      · exfalso; apply hgne; rw [ex41G_r4 hx3, ex41G_r4 (by linarith)]

/-- For all $x, y \in (-2, 2)$ with `ex41G x ≠ ex41G y`, the rational quasi-contraction bound
$d(fx, fy) < m(x, y) / (m(x, y) + 1)$ holds strictly. -/
theorem ex41_dist_lt_quasiM_div (x y : Set.Ioo (-2 : ℝ) 2) (hne : ex41G x ≠ ex41G y) :
    dist (ex41F x) (ex41F y) < quasiM ex41F ex41G x y / (quasiM ex41F ex41G x y + 1) := by
  rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
  · exact ex41_dist_lt_of_le hxy hne
  · rw [dist_comm (ex41F x) (ex41F y), quasiM_comm]
    exact ex41_dist_lt_of_le hyx hne.symm

/-- The repaired control map $G(s, t) = s - (s + 1) t$ is an Ansari $C$-class function on
$[0, \infty)^2$. -/
theorem isCClassFunction_mul_add_sub :
    IsCClassFunction (fun s t : ℝ ↦ s - (s + 1) * t) := by
  rw [isCClassFunction_iff]
  have hcont : ContinuousOn (Function.uncurry fun s t : ℝ ↦ s - (s + 1) * t)
      (Set.Ici 0 ×ˢ Set.Ici 0) :=
    (continuous_fst.sub ((continuous_fst.add continuous_const).mul continuous_snd)).continuousOn
  refine ⟨hcont, fun s hs t ht ↦ ?_, fun s hs t _ heq ↦ Or.inr ?_⟩
  · nlinarith
  · have hpos : (0 : ℝ) < s + 1 := by linarith
    have hmul : (s + 1) * t = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hpos.ne'

/-- The control map $G(s, t) = s - (s + 1) t$ satisfies modified property $C_G^m$ at threshold
$c_G = 0$. -/
theorem hasModCGProperty_mul_add_sub :
    HasModCGProperty (fun s t : ℝ ↦ s - (s + 1) * t) 0 := by
  rw [hasModCGProperty_iff]
  refine ⟨le_rfl, fun s hs _ _ hgt ↦ ?_, fun t ht ↦ by nlinarith⟩
  have hpos : 0 < s + 1 := by linarith
  exact (lt_div_iff₀ hpos).mpr (by linarith)

/-- Verification of `(4.1)` for `(ex41F, ex41G)` whenever `ex41G x ≠ ex41G y` under both
$G(s, t) = s - t$ and $G(s, t) = s - (s + 1) t$ at $c_G = 0$. -/
theorem ex41_contraction_both_G (x y : Set.Ioo (-2 : ℝ) 2) (hne : ex41G x ≠ ex41G y) :
    (0 ≤ quasiM ex41F ex41G x y / (quasiM ex41F ex41G x y + 1) - dist (ex41F x) (ex41F y) ∧
      quasiM ex41F ex41G x y / (quasiM ex41F ex41G x y + 1) - dist (ex41F x) (ex41F y) <
        quasiM ex41F ex41G x y - dist (ex41F x) (ex41F y)) ∧
      (0 ≤ quasiM ex41F ex41G x y / (quasiM ex41F ex41G x y + 1) - dist (ex41F x) (ex41F y) ∧
      quasiM ex41F ex41G x y / (quasiM ex41F ex41G x y + 1) - dist (ex41F x) (ex41F y) <
        quasiM ex41F ex41G x y - (quasiM ex41F ex41G x y + 1) * dist (ex41F x) (ex41F y)) := by
  have hlt := ex41_dist_lt_quasiM_div x y hne
  have hm_pos : 0 < quasiM ex41F ex41G x y :=
    lt_of_lt_of_le (dist_pos.mpr hne) (dist_le_quasiM ex41F ex41G x y)
  have hdiv_lt : quasiM ex41F ex41G x y / (quasiM ex41F ex41G x y + 1) <
      quasiM ex41F ex41G x y := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
  have hdiff_pos : 0 < quasiM ex41F ex41G x y / (quasiM ex41F ex41G x y + 1) -
      dist (ex41F x) (ex41F y) := sub_pos.mpr hlt
  have h_repaired : (quasiM ex41F ex41G x y - (quasiM ex41F ex41G x y + 1) *
      dist (ex41F x) (ex41F y)) -
      (quasiM ex41F ex41G x y / (quasiM ex41F ex41G x y + 1) - dist (ex41F x) (ex41F y)) =
      quasiM ex41F ex41G x y * (quasiM ex41F ex41G x y / (quasiM ex41F ex41G x y + 1) -
        dist (ex41F x) (ex41F y)) := by
    have hden : quasiM ex41F ex41G x y + 1 ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨⟨hdiff_pos.le, by linarith⟩, ⟨hdiff_pos.le, ?_⟩⟩
  linarith [mul_pos hm_pos hdiff_pos]

/-- The pair `(ex41F, ex41G)` satisfies all hypotheses of the $C_G$-threshold and modified-$C_G^m$
rational quasi-contraction coincidence theorems (using $G(s, t) = s - (s + 1) t$ with $c_G = 0$),
and `1/4` is its unique coincidence point and unique point of coincidence. -/
theorem existsUnique_isPointOfCoincidence_ex41 :
    (∀ x : Set.Ioo (-2 : ℝ) 2, Function.IsCoincidencePt ex41F ex41G x ↔
      x = ⟨1 / 4, by norm_num⟩) ∧
      ∃! u : Set.Ioo (-2 : ℝ) 2, Function.IsPointOfCoincidence ex41F ex41G u := by
  have : Nonempty (Set.Ioo (-2 : ℝ) 2) := ⟨⟨1 / 4, by norm_num⟩⟩
  have hiff : ∀ x : Set.Ioo (-2 : ℝ) 2, Function.IsCoincidencePt ex41F ex41G x ↔
      x = ⟨1 / 4, by norm_num⟩ := fun x ↦ by
    rw [Function.isCoincidencePt_iff, Subtype.ext_iff]
    constructor
    · intro h
      apply Subtype.ext
      rcases le_or_gt (x : ℝ) (-1) with hx1 | hx1
      · rw [ex41F_r1 hx1, ex41G_r1 hx1] at h; norm_num at h
      · rcases lt_or_ge (x : ℝ) 0 with hx2 | hx2
        · rw [ex41F_r2 hx1 hx2, ex41G_r23 hx1 (by linarith)] at h; linarith
        · rcases lt_or_ge (x : ℝ) 1 with hx3 | hx3
          · rw [ex41F_r3 hx2 hx3, ex41G_r23 hx1 hx3] at h; dsimp; linarith
          · rw [ex41F_r4 hx3, ex41G_r4 hx3] at h; norm_num at h
    · intro hx
      rw [hx, ex41F_r3 (by norm_num) (by norm_num), ex41G_r23 (by norm_num) (by norm_num)]
      norm_num
  have hiii : ∀ t s : ℕ → ℝ, (∀ n, 0 < t n) → (∀ n, 0 < s n) →
      (∃ L > 0, Tendsto t atTop (𝓝 L) ∧ Tendsto s atTop (𝓝 L)) →
      (∀ n, t n < s n / (s n + 1)) →
      Filter.limsup (fun n ↦ ((s n / (s n + 1) - t n : ℝ) : EReal)) atTop < ((0 : ℝ) : EReal) :=
    fun t s _ _ ⟨L, hL, ht_lim, hs_lim⟩ _ ↦ by
      have hden : L + 1 ≠ 0 := by linarith
      have hlim : Tendsto (fun n ↦ s n / (s n + 1) - t n) atTop (𝓝 (L / (L + 1) - L)) :=
        (hs_lim.div (hs_lim.add tendsto_const_nhds) hden).sub ht_lim
      have hlt : L / (L + 1) < L := (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
      exact ereal_limsup_lt_of_tendsto hlim (by linarith)
  refine ⟨hiff, existsUnique_isPointOfCoincidence_of_quasiRat_modCG hasModCGProperty_mul_add_sub
    (fun x y hne ↦ (ex41_contraction_both_G x y hne).2) range_ex41F_subset_range_ex41G
    (Or.inl isComplete_range_ex41G) hiii⟩

/-- **Formalization note**: for `G(s, t) = s - t` and `cG = 0`, the unguarded rational
quasi-contraction condition `(4.1)` fails for `(ex41F, ex41G)` at the coincidence pair
`(1/4, 1/4)`. -/
theorem not_unrestricted_ex41_at_quarter :
    let q : Set.Ioo (-2 : ℝ) 2 := ⟨1 / 4, by norm_num⟩
    ¬ (0 ≤ quasiM ex41F ex41G q q / (quasiM ex41F ex41G q q + 1) - dist (ex41F q) (ex41F q) ∧
        quasiM ex41F ex41G q q / (quasiM ex41F ex41G q q + 1) - dist (ex41F q) (ex41F q) <
          quasiM ex41F ex41G q q - dist (ex41F q) (ex41F q)) := by
  let q : Set.Ioo (-2 : ℝ) 2 := ⟨1 / 4, by norm_num⟩
  have hq : Function.IsCoincidencePt ex41F ex41G q :=
    (existsUnique_isPointOfCoincidence_ex41.1 q).mpr rfl
  exact not_unrestricted_rationalQuasi_at_coincidence (G := fun s t ↦ s - t) (cG := 0)
    (by norm_num) hq

end Example41

section NonVacuityWitnesses

open Filter
open scoped Topology

/-- Three-point complete carrier $\{0, 10, 40\} \subset \mathbb{R}$. -/
noncomputable def posThreshCarrier : Set ℝ := {0, 10, 40}

/-- Unfolding identity for `posThreshCarrier`. -/
lemma posThreshCarrier_def : posThreshCarrier = ({0, 10, 40} : Set ℝ) := rfl

/-- Non-constant self-mapping on `{0, 10, 40}` taking `0, 10 ↦ 0` and `40 ↦ 10`, witnessing
non-vacuity of Theorems 3.1–3.5 at strictly positive threshold `cG = 1 > 0`. -/
noncomputable def posThreshF (x : posThreshCarrier) : posThreshCarrier :=
  if (x : ℝ) = 40 then ⟨10, by simp [posThreshCarrier]⟩ else ⟨0, by simp [posThreshCarrier]⟩

/-- Unfolding identity for `posThreshF`. -/
lemma posThreshF_def :
    posThreshF = fun x : posThreshCarrier ↦
      if (x : ℝ) = 40 then ⟨10, by simp [posThreshCarrier]⟩
      else ⟨0, by simp [posThreshCarrier]⟩ :=
  rfl

/-- Joint non-vacuity witness at $c_G = 1 > 0$ with $G(s, t) = \frac{s}{1 + t}$,
$\zeta(t, s) = \frac{s}{1 + t} - \frac{1}{10}$ (not an ordinary simulation function), and
non-constant `posThreshF`: satisfies every hypothesis of Theorems 3.1–3.5 simultaneously. -/
theorem existsUnique_common_fixedPt_posThresh :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (_ : Nonempty X)
      (G : ℝ → ℝ → ℝ) (cG : ℝ) (ζ : ℝ → ℝ → ℝ) (f g : X → X),
      0 < cG ∧ ¬ IsSimulationFunction ζ ∧ (∃ x y : X, f x ≠ f y) ∧
        IsZGContractionWith G cG ζ f g ∧ Set.range f ⊆ Set.range g ∧
        IsComplete (Set.range g) ∧ Continuous g ∧ Function.Commute f g ∧
        Function.AreWeaklyCompatible f g ∧
        ∃! xStar : X, Function.IsFixedPt f xStar ∧ Function.IsFixedPt g xStar := by
  have hclosed : IsClosed posThreshCarrier :=
    (((Set.finite_singleton (40 : ℝ)).insert 10).insert 0).isClosed
  have : CompleteSpace posThreshCarrier := hclosed.completeSpace_coe
  have : Nonempty posThreshCarrier := ⟨⟨0, by simp [posThreshCarrier_def]⟩⟩
  have hval_eval : ∀ z : posThreshCarrier,
      ((z : ℝ) = 0 → (posThreshF z : ℝ) = 0) ∧
      ((z : ℝ) = 10 → (posThreshF z : ℝ) = 0) ∧
      ((z : ℝ) = 40 → (posThreshF z : ℝ) = 10) := fun z ↦ by
    rw [posThreshF_def]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;> dsimp only <;> split_ifs <;> linarith
  have hcontr : IsZGContractionWith (fun s t : ℝ ↦ s / (1 + t)) 1
      (fun t s : ℝ ↦ s / (1 + t) - 1 / 10) posThreshF id := by
    rw [isZGContractionWith_iff]
    refine ⟨isCGSimulationFunction_div_one_add_sub_one, fun x y hne ↦ ?_⟩
    have hx := x.2
    have hy := y.2
    simp only [posThreshCarrier_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    have hxy : (x : ℝ) ≠ (y : ℝ) := fun h ↦ hne (Subtype.ext h)
    rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
    simp only [id_eq]
    rcases hx with hx0 | hx10 | hx40 <;> rcases hy with hy0 | hy10 | hy40
    · exact False.elim (hxy (hx0.trans hy0.symm))
    · rw [(hval_eval x).1 hx0, (hval_eval y).2.1 hy10, hx0, hy10]; norm_num
    · rw [(hval_eval x).1 hx0, (hval_eval y).2.2 hy40, hx0, hy40]; norm_num
    · rw [(hval_eval x).2.1 hx10, (hval_eval y).1 hy0, hx10, hy0]; norm_num
    · exact False.elim (hxy (hx10.trans hy10.symm))
    · rw [(hval_eval x).2.1 hx10, (hval_eval y).2.2 hy40, hx10, hy40]; norm_num
    · rw [(hval_eval x).2.2 hx40, (hval_eval y).1 hy0, hx40, hy0]; norm_num
    · rw [(hval_eval x).2.2 hx40, (hval_eval y).2.1 hy10, hx40, hy10]; norm_num
    · exact False.elim (hxy (hx40.trans hy40.symm))
  have hnonconst : posThreshF ⟨0, by simp [posThreshCarrier_def]⟩ ≠
      posThreshF ⟨40, by simp [posThreshCarrier_def]⟩ := fun h ↦ by
    have hv := congrArg Subtype.val h
    rw [(hval_eval _).1 rfl, (hval_eval _).2.2 rfl] at hv
    norm_num at hv
  have huniq := existsUnique_common_fixedPt_of_isSuzukiZGContraction_of_continuous_commute
    ⟨_, hcontr.isSuzukiZGContractionWith⟩ (by simp) continuous_id (fun _ ↦ rfl)
    (Function.areWeaklyCompatible_id_right posThreshF)
  exact ⟨posThreshCarrier, inferInstance, inferInstance, inferInstance,
    fun s t ↦ s / (1 + t), 1, fun t s ↦ s / (1 + t) - 1 / 10, posThreshF, id,
    zero_lt_one, not_isSimulationFunction_div_one_add_sub_one, ⟨_, _, hnonconst⟩,
    hcontr, by simp, Set.range_id.symm ▸ isComplete_univ, continuous_id, fun _ ↦ rfl,
    Function.areWeaklyCompatible_id_right posThreshF, huniq⟩

/-- Infinite closed carrier $\{10 n : n \in \mathbb{N}\} \subset \mathbb{R}$. -/
noncomputable def infPosThreshCarrier : Set ℝ := Set.range (fun n : ℕ ↦ (10 * n : ℝ))

/-- Unfolding identity for `infPosThreshCarrier`. -/
lemma infPosThreshCarrier_def :
    infPosThreshCarrier = Set.range (fun n : ℕ ↦ (10 * n : ℝ)) :=
  rfl

private lemma isClosed_range_const_mul_natCast {c : ℝ} (hc : 1 ≤ c) :
    IsClosed (Set.range (fun n : ℕ ↦ c * (n : ℝ))) := by
  rw [isClosed_iff_clusterPt]
  intro a ha
  by_contra hnot
  have hc0 : 0 < c := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (|a| / c + 1)
  have hfin : (Finset.image (fun k : ℕ ↦ c * (k : ℝ)) (Finset.range (n + 1)) : Set ℝ).Finite :=
    Finset.finite_toSet _
  have hdisj : ∀ᶠ y in 𝓝 a, y ∉ (Finset.image (fun k : ℕ ↦ c * (k : ℝ))
      (Finset.range (n + 1)) : Set ℝ) := by
    have hne_fin : a ∉ (Finset.image (fun k : ℕ ↦ c * (k : ℝ))
        (Finset.range (n + 1)) : Set ℝ) := fun h ↦ by
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at h
      obtain ⟨k, _, hk⟩ := h
      exact hnot ⟨k, hk⟩
    exact hfin.isClosed.isOpen_compl.mem_nhds hne_fin
  have hinter := ha.neBot.nonempty_of_mem
    (Filter.inter_mem
      (Filter.mem_inf_of_left (Filter.inter_mem (Metric.ball_mem_nhds a zero_lt_one) hdisj))
      (Filter.mem_inf_of_right (Filter.mem_principal_self _)))
  obtain ⟨y, ⟨hy_ball, hy_not⟩, k, rfl⟩ := hinter
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
    not_exists, not_and] at hy_not
  have hk_ge : n + 1 ≤ k := by
    by_contra hlt
    exact hy_not k (Nat.lt_of_not_ge hlt) rfl
  have hk_real : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_ge
  rw [Metric.mem_ball, Real.dist_eq] at hy_ball
  have hc_mul : c * ((n : ℝ) + 1) ≤ c * (k : ℝ) := mul_le_mul_of_nonneg_left hk_real hc0.le
  have habs : c * ((n : ℝ) + 1) > |a| + c := by
    have hmul := (div_lt_iff₀ hc0).mp (by linarith : |a| / c < (n : ℝ))
    nlinarith
  have hle_y : c * (k : ℝ) ≤ |a| + 1 := by
    have hsub := abs_sub_lt_iff.mp hy_ball
    linarith [le_abs_self a]
  linarith

/-- Triple-scaling self-mapping $g(x) = 3 x$ on `{10 n : n ∈ ℕ}`, serving with `f(x) = 0` as
an infinite strictly positive-threshold ($c_G = 1$) witness with $g \neq \mathrm{id}$. -/
noncomputable def infPosThreshG (x : infPosThreshCarrier) : infPosThreshCarrier :=
  ⟨3 * (x : ℝ), by
    rcases x.2 with ⟨n, hn⟩
    exact ⟨3 * n, by push_cast; linarith⟩⟩

/-- Unfolding identity for `infPosThreshG`. -/
lemma infPosThreshG_def :
    infPosThreshG = fun x : infPosThreshCarrier ↦
      ⟨3 * (x : ℝ), by
        rcases x.2 with ⟨n, hn⟩
        exact ⟨3 * n, by push_cast; linarith⟩⟩ :=
  rfl

/-- Infinite positive-threshold ($c_G = 1 > 0$) joint non-vacuity witness with $g \neq \mathrm{id}$
satisfying all hypotheses of Theorems 3.1–3.5 simultaneously. -/
theorem existsUnique_common_fixedPt_infPosThresh :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (_ : Infinite X)
      (G : ℝ → ℝ → ℝ) (cG : ℝ) (ζ : ℝ → ℝ → ℝ) (f g : X → X),
      0 < cG ∧ ¬ IsSimulationFunction ζ ∧ g ≠ id ∧
        IsZGContractionWith G cG ζ f g ∧ Set.range f ⊆ Set.range g ∧
        IsComplete (Set.range g) ∧ Continuous g ∧ Function.Commute f g ∧
        Function.AreWeaklyCompatible f g ∧
        ∃! xStar : X, Function.IsFixedPt f xStar ∧ Function.IsFixedPt g xStar := by
  let z₀ : infPosThreshCarrier := ⟨0, ⟨0, by norm_num⟩⟩
  let f : infPosThreshCarrier → infPosThreshCarrier := fun _ ↦ z₀
  have hclosed_carrier : IsClosed infPosThreshCarrier :=
    isClosed_range_const_mul_natCast (c := 10) (by norm_num)
  have : CompleteSpace infPosThreshCarrier := hclosed_carrier.completeSpace_coe
  have : Nonempty infPosThreshCarrier := ⟨z₀⟩
  have : Infinite infPosThreshCarrier := Infinite.of_injective
    (fun n : ℕ ↦ (⟨(10 * n : ℝ), ⟨n, rfl⟩⟩ : infPosThreshCarrier)) fun a b h ↦ by
      have hv := congrArg Subtype.val h
      have hcast : (a : ℝ) = (b : ℝ) := by linarith
      exact Nat.cast_injective hcast
  have hcontr : IsZGContractionWith (fun s t : ℝ ↦ s / (1 + t)) 1
      (fun t s : ℝ ↦ s / (1 + t) - 1 / 10) f infPosThreshG := by
    rw [isZGContractionWith_iff]
    refine ⟨isCGSimulationFunction_div_one_add_sub_one, fun x y hne ↦ ?_⟩
    rcases x.2 with ⟨a, ha⟩
    rcases y.2 with ⟨b, hb⟩
    have hab : a ≠ b := fun h ↦
      hne (congrArg infPosThreshG (Subtype.ext (by rw [← ha, ← hb, h])))
    have hdist_ab : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
      rcases lt_trichotomy a b with h | rfl | h
      · have h1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        rw [abs_of_neg (by linarith)]; linarith
      · exact False.elim (hab rfl)
      · have h1 : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        rw [abs_of_pos (by linarith)]; linarith
    have hd_g : (30 : ℝ) ≤ dist (infPosThreshG x) (infPosThreshG y) := by
      rw [Subtype.dist_eq, Real.dist_eq, infPosThreshG_def]
      dsimp only
      rw [← ha, ← hb]
      rw [show 3 * (10 * (a : ℝ)) - 3 * (10 * (b : ℝ)) = 30 * ((a : ℝ) - (b : ℝ)) by ring,
        abs_mul, show |(30 : ℝ)| = 30 by norm_num]
      linarith
    have hd_f : dist (f x) (f y) = 0 := dist_self z₀
    rw [hd_f]
    linarith
  have hg_cont : Continuous infPosThreshG :=
    Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
  have hcomm : Function.Commute f infPosThreshG := fun _ ↦
    Subtype.ext (by simp [f, infPosThreshG_def, z₀])
  have hsub : Set.range f ⊆ Set.range infPosThreshG := by
    rintro _ ⟨_, rfl⟩
    exact ⟨z₀, Subtype.ext (by simp [f, infPosThreshG_def, z₀])⟩
  have hclosed_rg : IsClosed (Set.range infPosThreshG) := by
    have hpre : Set.range infPosThreshG =
        Subtype.val ⁻¹' Set.range (fun n : ℕ ↦ (30 * n : ℝ)) := by
      ext x
      simp only [Set.mem_range, Subtype.ext_iff, Set.mem_preimage]
      constructor
      · rintro ⟨⟨_, ⟨n, rfl⟩⟩, hx⟩
        exact ⟨n, by rw [infPosThreshG_def] at hx; dsimp only at hx; linarith⟩
      · rintro ⟨n, hx⟩
        exact ⟨⟨10 * n, ⟨n, rfl⟩⟩, by rw [infPosThreshG_def]; dsimp only; linarith⟩
    rw [hpre]
    exact (isClosed_range_const_mul_natCast (c := 30) (by norm_num)).preimage continuous_subtype_val
  have hgne_id : infPosThreshG ≠ id := fun h ↦ by
    have h1 := congrArg (fun φ ↦ (φ ⟨10, ⟨1, by norm_num⟩⟩ : ℝ)) h
    rw [infPosThreshG_def] at h1
    dsimp only at h1
    norm_num at h1
  have huniq := existsUnique_common_fixedPt_of_isSuzukiZGContraction_of_continuous_commute
    ⟨_, hcontr.isSuzukiZGContractionWith⟩ hsub hg_cont hcomm hcomm.areWeaklyCompatible
  exact ⟨infPosThreshCarrier, inferInstance, inferInstance, inferInstance,
    fun s t ↦ s / (1 + t), 1, fun t s ↦ s / (1 + t) - 1 / 10, f, infPosThreshG,
    zero_lt_one, not_isSimulationFunction_div_one_add_sub_one, hgne_id, hcontr, hsub,
    hclosed_rg.isComplete, hg_cont, hcomm, hcomm.areWeaklyCompatible, huniq⟩

/-- Identity map $f(x) = x$ on $\mathbb{R}$ paired with `connLinearG` as a connected,
non-constant, non-identity commuting witness for Theorems 3.1–3.5. -/
noncomputable def connLinearF : ℝ → ℝ := id

/-- Unfolding identity for `connLinearF`. -/
lemma connLinearF_def : connLinearF = (id : ℝ → ℝ) := rfl

/-- Doubling map $g(x) = 2 x$ on $\mathbb{R}$, forming with `connLinearF` a $(Z_G, g)$-contraction
at $(G(s, t) = s - t, c_G = 0, \zeta(t, s) = \frac{4}{5} s - t)$. -/
noncomputable def connLinearG (x : ℝ) : ℝ := 2 * x

/-- Unfolding identity for `connLinearG`. -/
lemma connLinearG_def : connLinearG = fun x : ℝ ↦ 2 * x := rfl

/-- Infinite connected non-constant, non-identity commuting witness on $\mathbb{R}$ satisfying all
hypotheses of Theorems 3.1–3.5 with unique common fixed point `0`. -/
theorem existsUnique_common_fixedPt_connLinear :
    ConnectedSpace ℝ ∧ Infinite ℝ ∧ (∃ x y : ℝ, connLinearF x ≠ connLinearF y) ∧
      connLinearG ≠ id ∧
      IsZGContractionWith (fun s t ↦ s - t) 0 (fun t s ↦ (4 / 5) * s - t)
        connLinearF connLinearG ∧
      Set.range connLinearF ⊆ Set.range connLinearG ∧
      IsComplete (Set.range connLinearG) ∧ Continuous connLinearG ∧
      Function.Commute connLinearF connLinearG ∧
      Function.AreWeaklyCompatible connLinearF connLinearG ∧
      (∃! xStar : ℝ, Function.IsFixedPt connLinearF xStar ∧
        Function.IsFixedPt connLinearG xStar) ∧
      Function.IsFixedPt connLinearF 0 ∧ Function.IsFixedPt connLinearG 0 := by
  have hcontr : IsZGContractionWith (fun s t ↦ s - t) 0 (fun t s ↦ (4 / 5) * s - t)
      connLinearF connLinearG := by
    rw [isZGContractionWith_iff]
    refine ⟨isCGSimulationFunction_sub_zero_iff.mpr (isSimulationFunction_mul_sub (by norm_num)),
      fun x y _ ↦ ?_⟩
    rw [connLinearF_def, connLinearG_def, Real.dist_eq, Real.dist_eq]
    dsimp only
    simp only [id_eq]
    rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    linarith [abs_nonneg (x - y)]
  have hsub : Set.range connLinearF ⊆ Set.range connLinearG := fun y _ ↦
    ⟨y / 2, by rw [connLinearG_def]; dsimp only; ring⟩
  have hrg : Set.range connLinearG = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun y ↦ ⟨y / 2, by rw [connLinearG_def]; dsimp only; ring⟩
  have hg_cont : Continuous connLinearG := continuous_const.mul continuous_id
  have hcomm : Function.Commute connLinearF connLinearG := fun _ ↦ rfl
  have huniq := existsUnique_common_fixedPt_of_isSuzukiZGContraction_of_continuous_commute
    ⟨_, hcontr.isSuzukiZGContractionWith⟩ hsub hg_cont hcomm hcomm.areWeaklyCompatible
  refine ⟨inferInstance, inferInstance, ⟨0, 1, by rw [connLinearF_def]; simp⟩,
    fun h ↦ by
      have h1 := congrFun h 1
      rw [connLinearG_def] at h1
      dsimp only at h1
      norm_num at h1,
    hcontr, hsub, hrg ▸ isComplete_univ, hg_cont, hcomm, hcomm.areWeaklyCompatible, huniq,
    rfl, by change connLinearG 0 = 0; rw [connLinearG_def]; dsimp only; norm_num⟩

end NonVacuityWitnesses

end Papers.arxiv_1708_05693
