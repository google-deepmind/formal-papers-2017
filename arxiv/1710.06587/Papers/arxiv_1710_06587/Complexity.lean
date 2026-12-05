module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Wei Xu, Jianfeng Shi, Hao Xu,
   Ming Chen, "Association and Load Optimization with User Priorities in Load-Coupled
   Heterogeneous Networks", arXiv:1710.06587 (v1), https://arxiv.org/abs/1710.06587. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Computational Complexity Analysis and Table I Bounds

Formalizes the operation-count models, asymptotic Big-O complexity compositions, exponential
speedup of DGP over EBP, and typical-parameter ceiling bounds from Section V and Table I
(`tab:complexity`) of Zhaohui Yang, Wei Xu, Jianfeng Shi, Hao Xu, and Ming Chen,
*Association and Load Optimization with User Priorities in Load-Coupled Heterogeneous Networks*
(`arXiv:1710.06587v1`).

## Main declarations

* `dgpOps`, `abpOps`, `ebpOps`, `ldpcOps`, `iulpOps`, `ibapcOps`, `icupaOps`: operation-count
  expressions for DGP, ABP, EBP, LDPC, IULP, IBAPC, and ICUPA.
* `isBigO_dgpOps`, `isBigO_iulpOps`, `isBigO_ibapcOps`, `isBigO_icupaOps`: asymptotic Big-O
  complexity composition theorems under `L = O(1 / √ε₀)`.
* `isLittleO_dgp_vs_ebp`, `isBigO_dgp_vs_ebp`: polynomial vs. exponential scaling comparison
  between DGP (`O(L_DG I J)`) and EBP (`O(L_EB I J 2^J)`).
* `inv_sqrt_ten_neg_five_le`, `logb_two_inv_ten_neg_five_le`: integer ceiling bounds
  `1 / √(10⁻⁵) ≤ 317` and `log₂(1 / 10⁻⁵) ≤ 17`.
* `dgpOps_typical_le`, `abpOps_typical_eq`, `ebpOps_typical_eq`,
  `iulpOps_simplified_typical_le`, `iulpOps_typical_le`, `ibapcOps_typical_le`,
  `icupaOps_typical_le`: Table I typical-value complexity bounds for `ε₀ = ε₁ = ε₂ = 10⁻⁵`,
  `L_AB = L_EB = L_IU = L_IB = 5`, and `L_NM = 18`.

## Source correspondence

* Section V.A, DGP, ABP, and EBP complexities (`HetAssociationLong_arxiv_final.tex`, lines 629–637).
* Section V.B, LDPC, IULP, and IBAPC complexities (`HetAssociationLong_arxiv_final.tex`,
  lines 639–656).
* Section V.C, ICUPA complexity (`HetAssociationLong_arxiv_final.tex`, lines 658–665).
* Typical parameter instantiations and Table I (`tab:complexity`,
  `HetAssociationLong_arxiv_final.tex`, lines 667–693).

## Formalization Notes

None.
-/

namespace Papers.arxiv_1710_06587

public section

/-! ### Algorithm Operation-Count Models -/

/-- Operation-count expression `L_DG * I * J` for the distributed gradient projection (DGP)
user association algorithm (Section V.A, line 631). -/
def dgpOps (L_DG I J : ℝ) : ℝ :=
  L_DG * I * J

theorem dgpOps_def (L_DG I J : ℝ) : dgpOps L_DG I J = L_DG * I * J := by
  delta dgpOps
  rfl

/-- Operation-count expression `L_AB * I * J` for the approximate belief propagation (ABP)
user association algorithm (Section V.A, line 634; Table I, row 2). -/
def abpOps (L_AB I J : ℝ) : ℝ :=
  L_AB * I * J

theorem abpOps_def (L_AB I J : ℝ) : abpOps L_AB I J = L_AB * I * J := by
  delta abpOps
  rfl

/-- Operation-count expression `L_EB * I * J * 2^J` for the exact belief propagation (EBP)
user association algorithm (Section V.A, line 636; Table I, row 3). -/
def ebpOps (L_EB : ℝ) (I J : ℕ) : ℝ :=
  L_EB * I * J * (2 : ℝ) ^ J

theorem ebpOps_def (L_EB : ℝ) (I J : ℕ) :
    ebpOps L_EB I J = L_EB * I * J * (2 : ℝ) ^ J := by
  delta ebpOps
  rfl

/-- Operation-count expression `L_LD * I * J * log₂(1 / ε₁)` for the load distribution and power
control (LDPC) inner bisection algorithm (Section V.B, line 645). -/
noncomputable def ldpcOps (L_LD I J ε₁ : ℝ) : ℝ :=
  L_LD * I * J * Real.logb 2 (1 / ε₁)

theorem ldpcOps_def (L_LD I J ε₁ : ℝ) :
    ldpcOps L_LD I J ε₁ = L_LD * I * J * Real.logb 2 (1 / ε₁) := by
  delta ldpcOps
  rfl

/-- Operation-count expression `L_IU * dgpOps L_DG I J + L_IU * ldpcOps L_LD I J ε₁` for the
iterative user association, load distribution, and power control (IULP) algorithm
(Section V.B, lines 647–648). -/
noncomputable def iulpOps (L_IU L_DG L_LD I J ε₁ : ℝ) : ℝ :=
  L_IU * dgpOps L_DG I J + L_IU * ldpcOps L_LD I J ε₁

theorem iulpOps_def (L_IU L_DG L_LD I J ε₁ : ℝ) :
    iulpOps L_IU L_DG L_LD I J ε₁ = L_IU * dgpOps L_DG I J + L_IU * ldpcOps L_LD I J ε₁ := by
  delta iulpOps
  rfl

/-- Operation-count expression `L_IB * L_DC * I * J + L_IB * L_NM * I^2 * J` for the iterative
BS association and power control (IBAPC) benchmark algorithm (Section V.B, line 655). -/
def ibapcOps (L_IB L_DC L_NM I J : ℝ) : ℝ :=
  L_IB * L_DC * I * J + L_IB * L_NM * I ^ 2 * J

theorem ibapcOps_def (L_IB L_DC L_NM I J : ℝ) :
    ibapcOps L_IB L_DC L_NM I J = L_IB * L_DC * I * J + L_IB * L_NM * I ^ 2 * J := by
  delta ibapcOps
  rfl

/-- Operation-count expression `L_IC * I * J * log₂(1 / ε₂)` for the inner-cell unequal power
allocation (ICUPA) algorithm (Section V.C, line 664). -/
noncomputable def icupaOps (L_IC I J ε₂ : ℝ) : ℝ :=
  L_IC * I * J * Real.logb 2 (1 / ε₂)

theorem icupaOps_def (L_IC I J ε₂ : ℝ) :
    icupaOps L_IC I J ε₂ = L_IC * I * J * Real.logb 2 (1 / ε₂) := by
  delta icupaOps
  rfl

/-! ### Asymptotic Complexity Composition Theorems -/

/-- When the dual gradient-projection iteration count satisfies `L_DG = O(1 / √ε₀)`, the DGP
complexity satisfies `dgpOps L_DG I J = O(I * J / √ε₀)` (Table I, row 1). -/
theorem isBigO_dgpOps {α : Type*} {l : Filter α} {L_DG I J ε₀ : α → ℝ}
    (hDG : L_DG =O[l] fun x ↦ 1 / Real.sqrt (ε₀ x)) :
    (fun x ↦ dgpOps (L_DG x) (I x) (J x)) =O[l]
      fun x ↦ I x * J x / Real.sqrt (ε₀ x) := by
  have hmul := hDG.mul (Asymptotics.isBigO_refl (fun x ↦ I x * J x) l)
  refine hmul.congr' ?_ ?_
  · filter_upwards with x
    rw [dgpOps_def]
    ring
  · filter_upwards with x
    ring

/-- When both `L_DG` and `L_LD` are `O(1 / √ε₀)` and `1 ≤ log₂(1 / ε₁)` eventually along `l`,
the two-stage IULP complexity simplifies to `O(L_IU * I * J * log₂(1 / ε₁) / √ε₀)`
(Section V.B, line 652; Table I, row 4). -/
theorem isBigO_iulpOps {α : Type*} {l : Filter α} {L_IU L_DG L_LD I J ε₀ ε₁ : α → ℝ}
    (hDG : L_DG =O[l] fun x ↦ 1 / Real.sqrt (ε₀ x))
    (hLD : L_LD =O[l] fun x ↦ 1 / Real.sqrt (ε₀ x))
    (hlog : ∀ᶠ x in l, 1 ≤ Real.logb 2 (1 / ε₁ x)) :
    (fun x ↦ iulpOps (L_IU x) (L_DG x) (L_LD x) (I x) (J x) (ε₁ x)) =O[l]
      fun x ↦ L_IU x * I x * J x * Real.logb 2 (1 / ε₁ x) / Real.sqrt (ε₀ x) := by
  have hone_le_log : (fun _ : α ↦ (1 : ℝ)) =O[l] fun x ↦ Real.logb 2 (1 / ε₁ x) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [hlog] with x hx
    have hnonneg : 0 ≤ Real.logb 2 (1 / ε₁ x) := by linarith
    rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg hnonneg, one_mul]
    exact hx
  have h1 : (fun x ↦ L_IU x * dgpOps (L_DG x) (I x) (J x)) =O[l]
      fun x ↦ L_IU x * I x * J x * Real.logb 2 (1 / ε₁ x) / Real.sqrt (ε₀ x) := by
    have hmul := ((Asymptotics.isBigO_refl (fun x ↦ L_IU x * I x * J x) l).mul hDG).mul
      hone_le_log
    refine hmul.congr' ?_ ?_
    · filter_upwards with x
      rw [dgpOps_def]
      ring
    · filter_upwards with x
      ring
  have h2 : (fun x ↦ L_IU x * ldpcOps (L_LD x) (I x) (J x) (ε₁ x)) =O[l]
      fun x ↦ L_IU x * I x * J x * Real.logb 2 (1 / ε₁ x) / Real.sqrt (ε₀ x) := by
    have hmul := (Asymptotics.isBigO_refl
      (fun x ↦ L_IU x * I x * J x * Real.logb 2 (1 / ε₁ x)) l).mul hLD
    refine hmul.congr' ?_ ?_
    · filter_upwards with x
      rw [ldpcOps_def]
      ring
    · filter_upwards with x
      ring
  simpa [iulpOps_def] using h1.add h2

/-- When `L_DC = O(1 / √ε₀)` and both complexity terms are nonnegative along `l`, the IBAPC
complexity satisfies `O(L_IB * I * J / √ε₀ + L_IB * L_NM * I^2 * J)`
(Section V.B, lines 654–655; Table I, row 5). -/
theorem isBigO_ibapcOps {α : Type*} {l : Filter α} {L_IB L_DC L_NM I J ε₀ : α → ℝ}
    (hDC : L_DC =O[l] fun x ↦ 1 / Real.sqrt (ε₀ x))
    (h1_nonneg : ∀ᶠ x in l, 0 ≤ L_IB x * I x * J x / Real.sqrt (ε₀ x))
    (h2_nonneg : ∀ᶠ x in l, 0 ≤ L_IB x * L_NM x * I x ^ 2 * J x) :
    (fun x ↦ ibapcOps (L_IB x) (L_DC x) (L_NM x) (I x) (J x)) =O[l]
      fun x ↦ L_IB x * I x * J x / Real.sqrt (ε₀ x) + L_IB x * L_NM x * I x ^ 2 * J x := by
  have h1 : (fun x ↦ L_IB x * L_DC x * I x * J x) =O[l]
      fun x ↦ L_IB x * I x * J x / Real.sqrt (ε₀ x) := by
    have hmul := (Asymptotics.isBigO_refl (fun x ↦ L_IB x * I x * J x) l).mul hDC
    refine hmul.congr' ?_ ?_
    · filter_upwards with x
      ring
    · filter_upwards with x
      ring
  have h2 := Asymptotics.isBigO_refl (fun x ↦ L_IB x * L_NM x * I x ^ 2 * J x) l
  refine (h1.add_add h2).congr' ?_ ?_
  · filter_upwards with x
    rw [ibapcOps_def]
  · filter_upwards [h1_nonneg, h2_nonneg] with x hx1 hx2
    rw [Real.norm_of_nonneg hx1, Real.norm_of_nonneg hx2]

/-- When the outer ICUPA iteration count satisfies `L_IC = O(1 / √ε₀)`, the ICUPA complexity
satisfies `icupaOps L_IC I J ε₂ = O(I * J * log₂(1 / ε₂) / √ε₀)`
(Section V.C, line 664; Table I, row 6). -/
theorem isBigO_icupaOps {α : Type*} {l : Filter α} {L_IC I J ε₀ ε₂ : α → ℝ}
    (hIC : L_IC =O[l] fun x ↦ 1 / Real.sqrt (ε₀ x)) :
    (fun x ↦ icupaOps (L_IC x) (I x) (J x) (ε₂ x)) =O[l]
      fun x ↦ I x * J x * Real.logb 2 (1 / ε₂ x) / Real.sqrt (ε₀ x) := by
  have hmul := hIC.mul (Asymptotics.isBigO_refl (fun x ↦ I x * J x * Real.logb 2 (1 / ε₂ x)) l)
  refine hmul.congr' ?_ ?_
  · filter_upwards with x
    rw [icupaOps_def]
    ring
  · filter_upwards with x
    ring

/-- For fixed positive `L_DG`, `L_EB` and `I ≥ 1`, the DGP operation count grows strictly more
slowly than the exponential EBP operation count as `J → ∞` (`dgpOps = o(ebpOps)`). -/
theorem isLittleO_dgp_vs_ebp {L_DG L_EB : ℝ} (hEB : 0 < L_EB) {I : ℕ} (hI : 1 ≤ I) :
    (fun J : ℕ ↦ dgpOps L_DG I J) =o[Filter.atTop] fun J : ℕ ↦ ebpOps L_EB I J := by
  have hI_pos : (0 : ℝ) < I := Nat.cast_pos.mpr (by omega)
  have h1 : (fun J : ℕ ↦ L_DG * (I : ℝ) * (J : ℝ)) =O[Filter.atTop]
      fun J : ℕ ↦ L_EB * (I : ℝ) * (J : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (|L_DG| / L_EB) ?_
    filter_upwards with J
    have hJ_nonneg : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hI_pos, abs_of_nonneg hJ_nonneg,
      Real.norm_of_nonneg (by positivity)]
    have hdiv : |L_DG| / L_EB * (L_EB * (I : ℝ) * (J : ℝ)) =
        |L_DG| * (I : ℝ) * (J : ℝ) := by
      field_simp
    linarith
  have h2 : (fun _ : ℕ ↦ (1 : ℝ)) =o[Filter.atTop] fun J : ℕ ↦ (2 : ℝ) ^ J := by
    refine Asymptotics.isLittleO_iff.mpr fun {c} hc ↦ ?_
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil (1 / c) + 1, fun J hJ ↦ ?_⟩
    have h1c : 1 / c ≤ (Nat.ceil (1 / c) : ℝ) := Nat.le_ceil (1 / c)
    have hNJ : (Nat.ceil (1 / c) : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast hJ
    have hJ2 : (J : ℝ) ≤ (2 : ℝ) ^ J := by
      exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    have hbound : 1 / c ≤ (2 : ℝ) ^ J := by linarith
    rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (by positivity)]
    exact (div_le_iff₀' hc).mp hbound
  refine (h1.mul_isLittleO h2).congr' ?_ ?_
  · filter_upwards with J
    rw [dgpOps_def, mul_one]
  · filter_upwards with J
    rw [ebpOps_def]

/-- Exponential complexity gap between DGP and EBP: for fixed `L_DG : ℝ`, `L_EB > 0`, and
`I ≥ 1`, `dgpOps L_DG I J = O(ebpOps L_EB I J)` as `J → ∞` (Section V.A, lines 631–636). -/
theorem isBigO_dgp_vs_ebp {L_DG L_EB : ℝ} (hEB : 0 < L_EB)
    {I : ℕ} (hI : 1 ≤ I) :
    (fun J : ℕ ↦ dgpOps L_DG I J) =O[Filter.atTop] fun J : ℕ ↦ ebpOps L_EB I J :=
  (isLittleO_dgp_vs_ebp hEB hI).isBigO

/-! ### Table I Typical Parameter Instantiations -/

/-- Integer ceiling bound `1 / √(10⁻⁵) ≤ 317` (line 673), verified from `10⁵ = 100000 ≤ 100489 =
317²`. -/
theorem inv_sqrt_ten_neg_five_le :
    1 / Real.sqrt ((10 : ℝ) ^ (-5 : ℤ)) ≤ 317 := by
  have hpow : (10 : ℝ) ^ (-5 : ℤ) = ((10 : ℝ) ^ (5 : ℕ))⁻¹ := by
    norm_num
  rw [hpow, Real.sqrt_inv, one_div, inv_inv, Real.sqrt_le_left (by norm_num)]
  norm_num

/-- Nonnegativity of `log₂(1 / 10⁻⁵)`. -/
private lemma logb_two_inv_ten_neg_five_nonneg :
    0 ≤ Real.logb 2 (1 / (10 : ℝ) ^ (-5 : ℤ)) := by
  refine Real.logb_nonneg one_lt_two ?_
  norm_num

/-- Integer ceiling bound `log₂(1 / 10⁻⁵) ≤ 17` (line 673), verified from `10⁵ = 100000 ≤ 131072
= 2¹⁷`. -/
theorem logb_two_inv_ten_neg_five_le :
    Real.logb 2 (1 / (10 : ℝ) ^ (-5 : ℤ)) ≤ 17 := by
  have h17 : (17 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (17 : ℕ)) := by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    norm_num
  rw [h17]
  refine Real.logb_le_logb_of_le one_lt_two (by norm_num) ?_
  norm_num

/-- Table I, row 1 typical-value bound for DGP with `ε₀ = 10⁻⁵`:
`dgpOps (1 / √(10⁻⁵)) I J ≤ 317 * I * J` (line 684). -/
theorem dgpOps_typical_le {I J : ℝ} (hI : 0 ≤ I) (hJ : 0 ≤ J) :
    dgpOps (1 / Real.sqrt ((10 : ℝ) ^ (-5 : ℤ))) I J ≤ 317 * I * J := by
  rw [dgpOps_def]
  have hIJ : 0 ≤ I * J := mul_nonneg hI hJ
  have h := mul_le_mul_of_nonneg_right inv_sqrt_ten_neg_five_le hIJ
  linarith [show 1 / Real.sqrt ((10 : ℝ) ^ (-5 : ℤ)) * I * J =
      1 / Real.sqrt ((10 : ℝ) ^ (-5 : ℤ)) * (I * J) by ring,
    show 317 * I * J = 317 * (I * J) by ring]

/-- Table I, row 2 typical-value identity for ABP with `L_AB = 5`:
`abpOps 5 I J = 5 * I * J` (line 685). -/
theorem abpOps_typical_eq (I J : ℝ) :
    abpOps 5 I J = 5 * I * J := by
  rw [abpOps_def]

/-- Table I, row 3 typical-value identity for EBP with `L_EB = 5`:
`ebpOps 5 I J = 5 * I * J * 2^J` (line 686). -/
theorem ebpOps_typical_eq (I J : ℕ) :
    ebpOps 5 I J = 5 * I * J * (2 : ℝ) ^ J := by
  rw [ebpOps_def]

/-- Table I, row 4 simplified typical-value bound for IULP with `L_IU = 5` and
`ε₀ = ε₁ = 10⁻⁵`: `5 * I * J * log₂(1 / 10⁻⁵) / √(10⁻⁵) ≤ 26945 * I * J`
(`5 * 317 * 17 = 26945`, line 687). -/
theorem iulpOps_simplified_typical_le {I J : ℝ} (hI : 0 ≤ I) (hJ : 0 ≤ J) :
    5 * I * J * Real.logb 2 (1 / (10 : ℝ) ^ (-5 : ℤ)) /
      Real.sqrt ((10 : ℝ) ^ (-5 : ℤ)) ≤ 26945 * I * J := by
  have hIJ : 0 ≤ I * J := mul_nonneg hI hJ
  have hprod : 1 / Real.sqrt ((10 : ℝ) ^ (-5 : ℤ)) *
      Real.logb 2 (1 / (10 : ℝ) ^ (-5 : ℤ)) ≤ 317 * 17 :=
    mul_le_mul inv_sqrt_ten_neg_five_le logb_two_inv_ten_neg_five_le
      logb_two_inv_ten_neg_five_nonneg (by norm_num)
  have h := mul_le_mul_of_nonneg_right hprod hIJ
  have hlhs : 5 * I * J * Real.logb 2 (1 / (10 : ℝ) ^ (-5 : ℤ)) /
      Real.sqrt ((10 : ℝ) ^ (-5 : ℤ)) =
      5 * (1 / Real.sqrt ((10 : ℝ) ^ (-5 : ℤ)) *
        Real.logb 2 (1 / (10 : ℝ) ^ (-5 : ℤ)) * (I * J)) := by
    ring
  linarith [show 26945 * I * J = 5 * (317 * 17 * (I * J)) by ring]

/-- Unsimplified two-term typical-value bound for IULP with `L_IU = 5`,
`L_DG = L_LD = 1 / √(10⁻⁵)`, and `ε₁ = 10⁻⁵`:
`iulpOps 5 (1 / √(10⁻⁵)) (1 / √(10⁻⁵)) I J (10⁻⁵) ≤ 28530 * I * J`
(`5 * 317 + 5 * 317 * 17 = 28530`, lines 647–648). -/
theorem iulpOps_typical_le {I J : ℝ} (hI : 0 ≤ I) (hJ : 0 ≤ J) :
    iulpOps 5 (1 / Real.sqrt ((10 : ℝ) ^ (-5 : ℤ)))
      (1 / Real.sqrt ((10 : ℝ) ^ (-5 : ℤ))) I J ((10 : ℝ) ^ (-5 : ℤ)) ≤
      28530 * I * J := by
  rw [iulpOps_def, ldpcOps_def]
  have hdgp := dgpOps_typical_le hI hJ
  have hsimp := iulpOps_simplified_typical_le hI hJ
  have hterm2 : 5 * (1 / Real.sqrt ((10 : ℝ) ^ (-5 : ℤ)) * I * J *
      Real.logb 2 (1 / (10 : ℝ) ^ (-5 : ℤ))) =
      5 * I * J * Real.logb 2 (1 / (10 : ℝ) ^ (-5 : ℤ)) /
        Real.sqrt ((10 : ℝ) ^ (-5 : ℤ)) := by
    ring
  linarith

/-- Table I, row 5 typical-value bound for IBAPC with `L_IB = 5`, `L_DC = 1 / √(10⁻⁵)`,
and `L_NM = 18`: `ibapcOps 5 (1 / √(10⁻⁵)) 18 I J ≤ 1585 * I * J + 90 * I^2 * J`
(`5 * 317 = 1585` and `5 * 18 = 90`, line 688). -/
theorem ibapcOps_typical_le {I J : ℝ} (hI : 0 ≤ I) (hJ : 0 ≤ J) :
    ibapcOps 5 (1 / Real.sqrt ((10 : ℝ) ^ (-5 : ℤ))) 18 I J ≤
      1585 * I * J + 90 * I ^ 2 * J := by
  rw [ibapcOps_def]
  have hIJ : 0 ≤ I * J := mul_nonneg hI hJ
  have h := mul_le_mul_of_nonneg_right inv_sqrt_ten_neg_five_le hIJ
  have hlhs : 5 * (1 / Real.sqrt ((10 : ℝ) ^ (-5 : ℤ))) * I * J =
      5 * (1 / Real.sqrt ((10 : ℝ) ^ (-5 : ℤ)) * (I * J)) := by
    ring
  linarith [show (1585 : ℝ) * I * J = 5 * (317 * (I * J)) by ring,
    show (5 : ℝ) * 18 * I ^ 2 * J = 90 * I ^ 2 * J by ring]

/-- Table I, row 6 typical-value bound for ICUPA with `L_IC = 1 / √(10⁻⁵)` and `ε₂ = 10⁻⁵`:
`icupaOps (1 / √(10⁻⁵)) I J (10⁻⁵) ≤ 5389 * I * J` (`317 * 17 = 5389`, line 689). -/
theorem icupaOps_typical_le {I J : ℝ} (hI : 0 ≤ I) (hJ : 0 ≤ J) :
    icupaOps (1 / Real.sqrt ((10 : ℝ) ^ (-5 : ℤ))) I J ((10 : ℝ) ^ (-5 : ℤ)) ≤
      5389 * I * J := by
  rw [icupaOps_def]
  have hIJ : 0 ≤ I * J := mul_nonneg hI hJ
  have hprod : 1 / Real.sqrt ((10 : ℝ) ^ (-5 : ℤ)) *
      Real.logb 2 (1 / (10 : ℝ) ^ (-5 : ℤ)) ≤ 317 * 17 :=
    mul_le_mul inv_sqrt_ten_neg_five_le logb_two_inv_ten_neg_five_le
      logb_two_inv_ten_neg_five_nonneg (by norm_num)
  have h := mul_le_mul_of_nonneg_right hprod hIJ
  have hlhs : 1 / Real.sqrt ((10 : ℝ) ^ (-5 : ℤ)) * I * J *
      Real.logb 2 (1 / (10 : ℝ) ^ (-5 : ℤ)) =
      1 / Real.sqrt ((10 : ℝ) ^ (-5 : ℤ)) *
        Real.logb 2 (1 / (10 : ℝ) ^ (-5 : ℤ)) * (I * J) := by
    ring
  linarith [show (5389 : ℝ) * I * J = 317 * 17 * (I * J) by ring]

end

end Papers.arxiv_1710_06587
