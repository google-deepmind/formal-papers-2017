module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Haradhan Kundu, Musavvir
   Ali, Zafar Ahsan, "Curvature properties of a special type of pure radiation metrics",
   arXiv:1703.10734 (v1), https://arxiv.org/abs/1703.10734. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1703_10734.PureRadiationComponents

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 3: Covariant Derivatives of `R`, `S`, `C`, `P`, and `T` for the Pure Radiation Metric

Formalizes all closed-form covariant derivative tables (`∇R`, `∇S`, `∇C`, `∇P`, `∇T`) and the
cyclic and Codazzi identities `\eqref{cst}` and `\eqref{codt}` of `arXiv:1703.10734v1`
(`main.tex` lines 274–299 and 385–396) for the pure radiation metric `prmMetric`.

## Main declarations

* `Papers.«arxiv-1703.10734».prmNablaROrdered`, `Papers.«arxiv-1703.10734».prmNablaREntry`,
  `Papers.«arxiv-1703.10734».covDeriv04_prm_riemann_eq`
* `Papers.«arxiv-1703.10734».prmNablaSEntry`,
  `Papers.«arxiv-1703.10734».covDeriv02_prm_ricci_eq`
* `Papers.«arxiv-1703.10734».prmNablaCOrdered`, `Papers.«arxiv-1703.10734».prmNablaCEntry`,
  `Papers.«arxiv-1703.10734».covDeriv04_prm_conformal_eq`
* `Papers.«arxiv-1703.10734».prmNablaPEntry`,
  `Papers.«arxiv-1703.10734».covDeriv04_prm_projective_eq`
* `Papers.«arxiv-1703.10734».prmNablaTEntry`,
  `Papers.«arxiv-1703.10734».covDeriv02_prm_energyMomentum_eq`,
  `Papers.«arxiv-1703.10734».prm_energyMomentum_cyclic_sum`,
  `Papers.«arxiv-1703.10734».prm_energyMomentum_codazzi_diff`

## Source correspondence

`main.tex` (`arXiv:1703.10734v1`), Section 3 (`\label{com}`,
lines 274–299 and 385–396). All declarations hold under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti.Manifold
open TopologicalSpace (Opens)
open TopologicalSpace.Opens
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1703_10734

/-! ### 1. Third-Order Partial Commutativity and Coordinate Differentiability Helpers -/

section PrmCovDerivHelpers

variable (w : Coord4 → ℝ) (hw_smooth : ContDiffOn ℝ ∞ w halfSpace4)
  (hw_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂)

include hw_smooth hw_indep_r in
private theorem prm_pd_w_comm (a b : Fin 4) (is : List (Fin 4)) {z : Coord4}
    (hz : z ∈ halfSpace4) :
    partialDeriv a (partialDeriv b (pd is w)) z =
      partialDeriv b (partialDeriv a (pd is w)) z := by
  let P := prmBaseFun w hw_smooth hw_indep_r 1 one_ne_zero
  have hwP : P.w = w := prmBaseFun_w w hw_smooth hw_indep_r 1 one_ne_zero
  have h := P.pd_w_comm a b is hz
  rwa [hwP] at h

include hw_smooth hw_indep_r in
private theorem prm_differentiableAt_pd_w (is : List (Fin 4)) {z : Coord4}
    (hz : z ∈ halfSpace4) : DifferentiableAt ℝ (pd is w) z := by
  let P := prmBaseFun w hw_smooth hw_indep_r 1 one_ne_zero
  have hwP : P.w = w := prmBaseFun_w w hw_smooth hw_indep_r 1 one_ne_zero
  have h := P.differentiableAt_pd_w is hz
  rwa [hwP] at h

include hw_smooth hw_indep_r in
private theorem prm_pd_w_r (is : List (Fin 4)) (z : Coord4) :
    partialDeriv 1 (pd is w) z = 0 := by
  let P := prmBaseFun w hw_smooth hw_indep_r 1 one_ne_zero
  have hwP : P.w = w := prmBaseFun_w w hw_smooth hw_indep_r 1 one_ne_zero
  have h := P.pd_w_r is z
  rwa [hwP] at h

private theorem pd_zero (φ : Coord4 → ℝ) : pd [] φ = φ := funext (pd_nil φ)

private theorem pd_singleton (i : Fin 4) (φ : Coord4 → ℝ) :
    pd [i] φ = partialDeriv i φ :=
  funext fun z ↦ by simp [pd_cons, pd_nil]

include hw_smooth hw_indep_r in
private theorem prm_pd_w_comm23 (a b c : Fin 4) {z : Coord4} (hz : z ∈ halfSpace4) :
    pd [a, b, c] w z = pd [a, c, b] w z := by
  have h := prm_pd_w_comm w hw_smooth hw_indep_r c b [a] hz
  rw [pd_singleton] at h
  simpa only [pd_cons, pd_nil] using h

include hw_smooth hw_indep_r in
private theorem prm_pd_w_comm12 (a b c : Fin 4) {z : Coord4} (hz : z ∈ halfSpace4) :
    pd [a, b, c] w z = pd [b, a, c] w z := by
  have heq : ∀ y ∈ halfSpace4, pd [a, b] w y = pd [b, a] w y := fun y hy ↦ by
    have h := prm_pd_w_comm w hw_smooth hw_indep_r b a [] hy
    rw [pd_zero] at h
    simpa only [pd_cons, pd_nil] using h
  have hd : DifferentiableAt ℝ (pd [a, b] w) z :=
    prm_differentiableAt_pd_w w hw_smooth hw_indep_r [a, b] hz
  have hc := partialDeriv_congr_on hz hd heq c
  simpa only [partialDeriv_pd, List.cons_append, List.nil_append] using hc

include hw_smooth hw_indep_r in
private theorem prm_pd_w_r_mid (a b : Fin 4) {z : Coord4} (hz : z ∈ halfSpace4) :
    pd [a, 1, b] w z = 0 := by
  have h1 : ∀ y ∈ halfSpace4, pd [a, 1] w y = 0 := fun y _ ↦ by
    have h := prm_pd_w_r w hw_smooth hw_indep_r [a] y
    rw [pd_singleton] at h
    simpa only [pd_cons, pd_nil] using h
  have hd : DifferentiableAt ℝ (pd [a, 1] w) z :=
    prm_differentiableAt_pd_w w hw_smooth hw_indep_r [a, 1] hz
  have hc := partialDeriv_congr_on hz hd h1 b
  rw [partialDeriv_const] at hc
  simpa only [partialDeriv_pd, List.cons_append, List.nil_append] using hc

include hw_smooth hw_indep_r in
private theorem prm_pd_w_r_fst (a b : Fin 4) {z : Coord4} (hz : z ∈ halfSpace4) :
    pd [1, a, b] w z = 0 := by
  rw [prm_pd_w_comm12 w hw_smooth hw_indep_r 1 a b hz]
  exact prm_pd_w_r_mid w hw_smooth hw_indep_r a b hz

include hw_smooth hw_indep_r in
private theorem prm_pd_w_r_last (a b : Fin 4) (z : Coord4) :
    pd [a, b, 1] w z = 0 := by
  simpa only [partialDeriv_pd, List.cons_append, List.nil_append] using
    prm_pd_w_r w hw_smooth hw_indep_r [a, b] z

include hw_smooth hw_indep_r in
private theorem prm_pd_w_symm_table {z : Coord4} (hz : z ∈ halfSpace4) :
    pd [3, 2] w z = pd [2, 3] w z ∧
    pd [2, 2, 0] w z = pd [0, 2, 2] w z ∧
    pd [2, 3, 0] w z = pd [0, 2, 3] w z ∧
    pd [3, 2, 0] w z = pd [0, 2, 3] w z ∧
    pd [3, 3, 0] w z = pd [0, 3, 3] w z ∧
    pd [2, 3, 2] w z = pd [2, 2, 3] w z ∧
    pd [3, 2, 2] w z = pd [2, 2, 3] w z ∧
    pd [3, 2, 3] w z = pd [2, 3, 3] w z ∧
    pd [3, 3, 2] w z = pd [2, 3, 3] w z ∧
    pd [2, 2, 1] w z = 0 ∧ pd [2, 3, 1] w z = 0 ∧
    pd [3, 2, 1] w z = 0 ∧ pd [3, 3, 1] w z = 0 := by
  have h32 : pd [3, 2] w z = pd [2, 3] w z := by
    have h := prm_pd_w_comm w hw_smooth hw_indep_r 2 3 [] hz
    rw [pd_zero] at h
    simpa only [pd_cons, pd_nil] using h
  refine ⟨h32, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [prm_pd_w_comm23 w hw_smooth hw_indep_r 2 2 0 hz,
      prm_pd_w_comm12 w hw_smooth hw_indep_r 2 0 2 hz]
  · rw [prm_pd_w_comm23 w hw_smooth hw_indep_r 2 3 0 hz,
      prm_pd_w_comm12 w hw_smooth hw_indep_r 2 0 3 hz]
  · rw [prm_pd_w_comm12 w hw_smooth hw_indep_r 3 2 0 hz,
      prm_pd_w_comm23 w hw_smooth hw_indep_r 2 3 0 hz,
      prm_pd_w_comm12 w hw_smooth hw_indep_r 2 0 3 hz]
  · rw [prm_pd_w_comm23 w hw_smooth hw_indep_r 3 3 0 hz,
      prm_pd_w_comm12 w hw_smooth hw_indep_r 3 0 3 hz]
  · exact prm_pd_w_comm23 w hw_smooth hw_indep_r 2 3 2 hz
  · rw [prm_pd_w_comm12 w hw_smooth hw_indep_r 3 2 2 hz,
      prm_pd_w_comm23 w hw_smooth hw_indep_r 2 3 2 hz]
  · exact prm_pd_w_comm12 w hw_smooth hw_indep_r 3 2 3 hz
  · rw [prm_pd_w_comm23 w hw_smooth hw_indep_r 3 3 2 hz,
      prm_pd_w_comm12 w hw_smooth hw_indep_r 3 2 3 hz]
  · exact prm_pd_w_r_last w hw_smooth hw_indep_r 2 2 z
  · exact prm_pd_w_r_last w hw_smooth hw_indep_r 2 3 z
  · exact prm_pd_w_r_last w hw_smooth hw_indep_r 3 2 z
  · exact prm_pd_w_r_last w hw_smooth hw_indep_r 3 3 z

include hw_smooth hw_indep_r in
private theorem differentiableAt_prmRiemannBasic {z : Coord4} (hz : z ∈ halfSpace4)
    (i j l m : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ prmRiemannBasic w y i j l m) z := by
  have hd_half :
      ∀ a b : Fin 4, DifferentiableAt ℝ (fun y : Coord4 ↦ -(y 2 * pd [a, b] w y / 2)) z :=
    fun a b ↦ by
      have hm : DifferentiableAt ℝ (fun y : Coord4 ↦ y 2 * pd [a, b] w y) z :=
        (differentiableAt_proj 2 z).mul (prm_differentiableAt_pd_w w hw_smooth hw_indep_r [a, b] hz)
      exact (differentiableAt_div hm (differentiableAt_const (2 : ℝ)) two_ne_zero).neg
  by_cases h : i = 0 ∧ l = 0
  · rcases h with ⟨rfl, rfl⟩
    fin_cases j <;> fin_cases m
    all_goals
      simp only [prmRiemannBasic_def, and_self, ↓reduceIte]
      first
      | exact differentiableAt_const 0
      | exact hd_half _ _
  · have hfn : (fun y ↦ prmRiemannBasic w y i j l m) = fun _ ↦ 0 :=
      funext fun y ↦ by simp [prmRiemannBasic_def, h]
    rw [hfn]; exact differentiableAt_const 0

include hw_smooth hw_indep_r in
private theorem differentiableAt_prmRiemannEntry {z : Coord4} (hz : z ∈ halfSpace4)
    (i j l m : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ prmRiemannEntry w y i j l m) z := by
  have hfn : (fun y ↦ prmRiemannEntry w y i j l m) = fun y ↦
      prmRiemannBasic w y i j l m - prmRiemannBasic w y j i l m -
        prmRiemannBasic w y i j m l + prmRiemannBasic w y j i m l :=
    funext fun y ↦ prmRiemannEntry_def w y i j l m
  rw [hfn]
  exact (((differentiableAt_prmRiemannBasic w hw_smooth hw_indep_r hz i j l m).sub
    (differentiableAt_prmRiemannBasic w hw_smooth hw_indep_r hz j i l m)).sub
    (differentiableAt_prmRiemannBasic w hw_smooth hw_indep_r hz i j m l)).add
    (differentiableAt_prmRiemannBasic w hw_smooth hw_indep_r hz j i m l)

include hw_smooth hw_indep_r in
private theorem differentiableAt_prmRicciEntry (p : ℝ) {z : Coord4} (hz : z ∈ halfSpace4)
    (i j : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ prmRicciEntry w p y i j) z := by
  by_cases h : i = 0 ∧ j = 0
  · rcases h with ⟨rfl, rfl⟩
    have hfn : (fun y ↦ prmRicciEntry w p y 0 0) =
        fun y ↦ -(p ^ 2 * (pd [2, 2] w y + pd [3, 3] w y) * y 2 / 2) :=
      funext fun y ↦ by simp [prmRicciEntry_def]
    rw [hfn]
    have hsum : DifferentiableAt ℝ (fun y : Coord4 ↦ pd [2, 2] w y + pd [3, 3] w y) z :=
      (prm_differentiableAt_pd_w w hw_smooth hw_indep_r [2, 2] hz).add
        (prm_differentiableAt_pd_w w hw_smooth hw_indep_r [3, 3] hz)
    have hmul : DifferentiableAt ℝ
        (fun y : Coord4 ↦ p ^ 2 * (pd [2, 2] w y + pd [3, 3] w y) * y 2) z :=
      (hsum.const_mul (p ^ 2)).mul (differentiableAt_proj 2 z)
    exact (differentiableAt_div hmul (differentiableAt_const (2 : ℝ)) two_ne_zero).neg
  · have hfn : (fun y ↦ prmRicciEntry w p y i j) = fun _ ↦ 0 :=
      funext fun y ↦ by simp [prmRicciEntry_def, h]
    rw [hfn]; exact differentiableAt_const 0

private def prmRiemannBasicDeriv (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) : ℝ :=
  if i = 0 ∧ l = 0 then
    match j, m with
    | 2, 2 => -((if v₀ = 2 then 1 else 0) * pd [2, 2] w z + z 2 * pd [2, 2, v₀] w z) / 2
    | 2, 3 | 3, 2 =>
        -((if v₀ = 2 then 1 else 0) * pd [2, 3] w z + z 2 * pd [2, 3, v₀] w z) / 2
    | 3, 3 => -((if v₀ = 2 then 1 else 0) * pd [3, 3] w z + z 2 * pd [3, 3, v₀] w z) / 2
    | _, _ => 0
  else 0

include hw_smooth hw_indep_r in
private theorem partialDeriv_prmRiemannBasic {z : Coord4} (hz : z ∈ halfSpace4)
    (v₀ i j l m : Fin 4) :
    partialDeriv v₀ (fun y ↦ prmRiemannBasic w y i j l m) z =
      prmRiemannBasicDeriv w v₀ z i j l m := by
  have hd_half : ∀ (a b : Fin 4),
      partialDeriv v₀ (fun y ↦ -(y 2 * pd [a, b] w y / 2)) z =
        -((if v₀ = 2 then 1 else 0) * pd [a, b] w z + z 2 * pd [a, b, v₀] w z) / 2 := by
    intro a b
    have hmul : (fun y : Coord4 ↦ -(y 2 * pd [a, b] w y / 2)) =
        fun y ↦ (-(1 / 2 : ℝ)) * (y 2 * pd [a, b] w y) := funext fun y ↦ by ring
    have hd_ab := prm_differentiableAt_pd_w w hw_smooth hw_indep_r [a, b] hz
    have hd_p : DifferentiableAt ℝ (fun y : Coord4 ↦ y 2 * pd [a, b] w y) z :=
      (differentiableAt_proj 2 z).mul hd_ab
    rw [hmul, partialDeriv_const_mul hd_p, partialDeriv_mul (differentiableAt_proj 2 z) hd_ab,
      partialDeriv_proj v₀ 2 z]
    simp only [partialDeriv_pd, List.cons_append, List.nil_append]
    ring
  by_cases h : i = 0 ∧ l = 0
  · rcases h with ⟨rfl, rfl⟩
    fin_cases j <;> fin_cases m
    all_goals
      simp only [prmRiemannBasic_def, prmRiemannBasicDeriv, and_self, ↓reduceIte]
      first
      | exact partialDeriv_const v₀ 0 z
      | exact hd_half _ _
  · have hfn : (fun y ↦ prmRiemannBasic w y i j l m) = fun _ ↦ 0 :=
      funext fun y ↦ by simp [prmRiemannBasic_def, h]
    rw [hfn, partialDeriv_const]; simp [prmRiemannBasicDeriv, h]

include hw_smooth hw_indep_r in
private theorem partialDeriv_prmRiemannEntry {z : Coord4} (hz : z ∈ halfSpace4)
    (v₀ i j l m : Fin 4) :
    partialDeriv v₀ (fun y ↦ prmRiemannEntry w y i j l m) z =
      prmRiemannBasicDeriv w v₀ z i j l m - prmRiemannBasicDeriv w v₀ z j i l m -
        prmRiemannBasicDeriv w v₀ z i j m l + prmRiemannBasicDeriv w v₀ z j i m l := by
  have hd1 := differentiableAt_prmRiemannBasic w hw_smooth hw_indep_r hz i j l m
  have hd2 := differentiableAt_prmRiemannBasic w hw_smooth hw_indep_r hz j i l m
  have hd3 := differentiableAt_prmRiemannBasic w hw_smooth hw_indep_r hz i j m l
  have hd4 := differentiableAt_prmRiemannBasic w hw_smooth hw_indep_r hz j i m l
  have hd12 : DifferentiableAt ℝ
      (fun y ↦ prmRiemannBasic w y i j l m - prmRiemannBasic w y j i l m) z :=
    hd1.sub hd2
  have hd123 : DifferentiableAt ℝ
      (fun y ↦ prmRiemannBasic w y i j l m - prmRiemannBasic w y j i l m -
        prmRiemannBasic w y i j m l) z :=
    hd12.sub hd3
  have hfn : (fun y ↦ prmRiemannEntry w y i j l m) = fun y ↦
      prmRiemannBasic w y i j l m - prmRiemannBasic w y j i l m -
        prmRiemannBasic w y i j m l + prmRiemannBasic w y j i m l :=
    funext fun y ↦ prmRiemannEntry_def w y i j l m
  rw [hfn, partialDeriv_add hd123 hd4, partialDeriv_sub hd12 hd3, partialDeriv_sub hd1 hd2,
    partialDeriv_prmRiemannBasic w hw_smooth hw_indep_r hz,
    partialDeriv_prmRiemannBasic w hw_smooth hw_indep_r hz,
    partialDeriv_prmRiemannBasic w hw_smooth hw_indep_r hz,
    partialDeriv_prmRiemannBasic w hw_smooth hw_indep_r hz]

private theorem covDeriv04_gprm_symm_reduction
    {F G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hF1 : ∀ i j l m, F i j l m = -F j i l m) (hF2 : ∀ i j l m, F i j l m = -F i j m l)
    (hF3 : ∀ i j l m, F i j l m = F l m i j)
    (hG1 : ∀ i j l m, G i j l m = -G j i l m) (hG2 : ∀ i j l m, G i j l m = -G i j m l)
    (hG3 : ∀ i j l m, G i j l m = G l m i j)
    (hord : ∀ i j l m, i < j → l < m → (i < l ∨ (i = l ∧ j ≤ m)) → F i j l m = G i j l m) :
    ∀ i j l m, F i j l m = G i j l m := by
  have hlt : ∀ i j l m, i < j → l < m → F i j l m = G i j l m := fun i j l m hij hlm ↦ by
    rcases lt_trichotomy i l with hil | rfl | hli
    · exact hord i j l m hij hlm (Or.inl hil)
    · rcases le_or_gt j m with hjm | hmj
      · exact hord i j i m hij hlm (Or.inr ⟨rfl, hjm⟩)
      · rw [hF3, hG3]; exact hord i m i j hlm hij (Or.inr ⟨rfl, le_of_lt hmj⟩)
    · rw [hF3, hG3]; exact hord l m i j hlm hij (Or.inl hli)
  intro i j l m
  by_cases h1 : i = j
  · subst h1
    have hF0 : F i i l m = 0 := by linarith [hF1 i i l m]
    have hG0 : G i i l m = 0 := by linarith [hG1 i i l m]
    linarith
  by_cases h2 : l = m
  · subst h2
    have hF0 : F i j l l = 0 := by linarith [hF2 i j l l]
    have hG0 : G i j l l = 0 := by linarith [hG2 i j l l]
    linarith
  rcases lt_or_gt_of_ne h1 with hij | hji <;> rcases lt_or_gt_of_ne h2 with hlm | hml
  · exact hlt i j l m hij hlm
  · rw [hF2, hG2, hlt i j m l hij hml]
  · rw [hF1, hG1, hlt j i l m hji hlm]
  · rw [hF1, hG1, hF2, hG2, hlt j i m l hji hml]

end PrmCovDerivHelpers

/-! ### 2. Tables and Proofs for `∇R`, `∇S`, `∇C`, `∇P`, and `∇T` of `prmMetric` -/

section PrmCovDerivTables

variable (w : Coord4 → ℝ) (hw_smooth : ContDiffOn ℝ ∞ w halfSpace4)
  (hw_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂)
  (p : ℝ) (hp : p ≠ 0)

/-- Ordered 13 independent nonzero components of `∇R` for `\eqref{prm}` (`main.tex` L275–277).
-/
def prmNablaROrdered (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) : ℝ :=
  if i = 0 then
    match v₀ with
    | 0 => match j, l, m with
      | 1, 0, 2 => p ^ 2 * pd [2, 2] w z / 2
      | 1, 0, 3 => p ^ 2 * pd [2, 3] w z / 2
      | 2, 0, 2 =>
          -(z 2 ^ 2 * pd [0, 2, 2] w z + 2 * p ^ 2 * z 1 * pd [2, 2] w z) / (2 * z 2)
      | 2, 0, 3 => -(pd [0, 2, 3] w z * z 2 / 2)
      | 2, 2, 3 => pd [2, 3] w z / 2
      | 3, 0, 3 =>
          (2 * p ^ 2 * z 1 * pd [3, 3] w z - z 2 ^ 2 * pd [0, 3, 3] w z) / (2 * z 2)
      | 3, 2, 3 => pd [3, 3] w z / 2
      | _, _, _ => 0
    | 2 => match j, l, m with
      | 2, 0, 2 => (pd [2, 2] w z - pd [2, 2, 2] w z * z 2) / 2
      | 2, 0, 3 => (pd [2, 3] w z - pd [2, 2, 3] w z * z 2) / 2
      | 3, 0, 3 => (pd [3, 3] w z - pd [2, 3, 3] w z * z 2) / 2
      | _, _, _ => 0
    | 3 => match j, l, m with
      | 2, 0, 2 => -(pd [2, 2, 3] w z * z 2 / 2)
      | 2, 0, 3 => -(pd [2, 3, 3] w z * z 2 / 2)
      | 3, 0, 3 => -(pd [3, 3, 3] w z * z 2 / 2)
      | _, _, _ => 0
    | _ => 0
  else 0

theorem prmNablaROrdered_def (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) :
    prmNablaROrdered w p v₀ z i j l m =
      if i = 0 then
        match v₀ with
        | 0 => match j, l, m with
          | 1, 0, 2 => p ^ 2 * pd [2, 2] w z / 2
          | 1, 0, 3 => p ^ 2 * pd [2, 3] w z / 2
          | 2, 0, 2 =>
              -(z 2 ^ 2 * pd [0, 2, 2] w z + 2 * p ^ 2 * z 1 * pd [2, 2] w z) / (2 * z 2)
          | 2, 0, 3 => -(pd [0, 2, 3] w z * z 2 / 2)
          | 2, 2, 3 => pd [2, 3] w z / 2
          | 3, 0, 3 =>
              (2 * p ^ 2 * z 1 * pd [3, 3] w z - z 2 ^ 2 * pd [0, 3, 3] w z) / (2 * z 2)
          | 3, 2, 3 => pd [3, 3] w z / 2
          | _, _, _ => 0
        | 2 => match j, l, m with
          | 2, 0, 2 => (pd [2, 2] w z - pd [2, 2, 2] w z * z 2) / 2
          | 2, 0, 3 => (pd [2, 3] w z - pd [2, 2, 3] w z * z 2) / 2
          | 3, 0, 3 => (pd [3, 3] w z - pd [2, 3, 3] w z * z 2) / 2
          | _, _, _ => 0
        | 3 => match j, l, m with
          | 2, 0, 2 => -(pd [2, 2, 3] w z * z 2 / 2)
          | 2, 0, 3 => -(pd [2, 3, 3] w z * z 2 / 2)
          | 3, 0, 3 => -(pd [3, 3, 3] w z * z 2 / 2)
          | _, _, _ => 0
        | _ => 0
      else 0 := by rfl

private def orderedEntry (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j l m : Fin 4) : ℝ :=
  if i = j ∨ l = m then 0
  else
    let a := min i j; let b := max i j; let s1 : ℝ := if i < j then 1 else -1
    let c := min l m; let d := max l m; let s2 : ℝ := if l < m then 1 else -1
    if c < a ∨ (c = a ∧ d < b) then s1 * s2 * F c d a b
    else s1 * s2 * F a b c d

private theorem orderedEntry_antisymm_first (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (i j l m : Fin 4) : orderedEntry F i j l m = -orderedEntry F j i l m := by
  simp only [orderedEntry]
  by_cases h1 : i = j
  · simp [h1]
  by_cases h2 : l = m
  · simp [h2]
  have h1' : j ≠ i := Ne.symm h1
  simp only [h1, h1', h2, or_self, ↓reduceIte, min_comm j i, max_comm j i]
  rcases lt_or_gt_of_ne h1 with hij | hji
  · simp only [hij, not_lt_of_gt hij, ↓reduceIte]
    split_ifs <;> ring
  · simp only [hji, not_lt_of_gt hji, ↓reduceIte]
    split_ifs <;> ring

private theorem orderedEntry_antisymm_last (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (i j l m : Fin 4) : orderedEntry F i j l m = -orderedEntry F i j m l := by
  simp only [orderedEntry]
  by_cases h1 : i = j
  · simp [h1]
  by_cases h2 : l = m
  · simp [h2]
  have h2' : m ≠ l := Ne.symm h2
  simp only [h1, h2, h2', or_self, ↓reduceIte, min_comm m l, max_comm m l]
  rcases lt_or_gt_of_ne h2 with hlm | hml
  · simp only [hlm, not_lt_of_gt hlm, ↓reduceIte]
    split_ifs <;> ring
  · simp only [hml, not_lt_of_gt hml, ↓reduceIte]
    split_ifs <;> ring

private theorem orderedEntry_swap_pairs (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (i j l m : Fin 4) : orderedEntry F i j l m = orderedEntry F l m i j := by
  simp only [orderedEntry]
  by_cases h1 : i = j
  · simp [h1]
  by_cases h2 : l = m
  · simp [h2]
  simp only [h1, h2, or_self, ↓reduceIte]
  by_cases hc1 : min l m < min i j ∨ (min l m = min i j ∧ max l m < max i j)
  · have hc2 : ¬(min i j < min l m ∨ (min i j = min l m ∧ max i j < max l m)) := by
      rw [not_or, not_and, not_lt, not_lt]
      rcases hc1 with h | ⟨he, h⟩
      · exact ⟨h.le, fun he' ↦ absurd h (he' ▸ lt_irrefl _)⟩
      · exact ⟨he.le, fun _ ↦ h.le⟩
    simp only [hc1, hc2, ↓reduceIte]; ring
  · by_cases hc2 : min i j < min l m ∨ (min i j = min l m ∧ max i j < max l m)
    · simp only [hc1, hc2, ↓reduceIte]; ring
    · have hc1' := hc1; have hc2' := hc2
      rw [not_or, not_and, not_lt, not_lt] at hc1' hc2'
      have ha : min i j = min l m := le_antisymm hc1'.1 hc2'.1
      have hb : max i j = max l m := le_antisymm (hc1'.2 ha.symm) (hc2'.2 ha)
      rw [ha, hb]; split_ifs <;> ring

/-- Full `(0, 5)` component table `R_{ijlm, v₀}` for the pure radiation metric `\eqref{prm}`. -/
def prmNablaREntry (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) : ℝ :=
  if i = j ∨ l = m then 0
  else
    let a := min i j; let b := max i j; let s1 : ℝ := if i < j then 1 else -1
    let c := min l m; let d := max l m; let s2 : ℝ := if l < m then 1 else -1
    if c < a ∨ (c = a ∧ d < b) then s1 * s2 * prmNablaROrdered w p v₀ z c d a b
    else s1 * s2 * prmNablaROrdered w p v₀ z a b c d

theorem prmNablaREntry_def (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) :
    prmNablaREntry w p v₀ z i j l m =
      if i = j ∨ l = m then 0
      else
        let a := min i j; let b := max i j; let s1 : ℝ := if i < j then 1 else -1
        let c := min l m; let d := max l m; let s2 : ℝ := if l < m then 1 else -1
        if c < a ∨ (c = a ∧ d < b) then s1 * s2 * prmNablaROrdered w p v₀ z c d a b
        else s1 * s2 * prmNablaROrdered w p v₀ z a b c d := by rfl

private theorem prmNablaREntry_antisymm_first (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) :
    prmNablaREntry w p v₀ z i j l m = -prmNablaREntry w p v₀ z j i l m :=
  orderedEntry_antisymm_first (prmNablaROrdered w p v₀ z) i j l m

private theorem prmNablaREntry_antisymm_last (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) :
    prmNablaREntry w p v₀ z i j l m = -prmNablaREntry w p v₀ z i j m l :=
  orderedEntry_antisymm_last (prmNablaROrdered w p v₀ z) i j l m

private theorem prmNablaREntry_swap_pairs (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) :
    prmNablaREntry w p v₀ z i j l m = prmNablaREntry w p v₀ z l m i j :=
  orderedEntry_swap_pairs (prmNablaROrdered w p v₀ z) i j l m

private theorem covDeriv04_prm_riemann_symms (z : halfSpace4) (v₀ i j l m : Fin 4) :
    (covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) z (coordField4 v₀ z)
        (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) =
      -covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) z (coordField4 v₀ z)
        (coordField4 j z) (coordField4 i z) (coordField4 l z) (coordField4 m z)) ∧
    (covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) z (coordField4 v₀ z)
        (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) =
      -covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) z (coordField4 v₀ z)
        (coordField4 i z) (coordField4 j z) (coordField4 m z) (coordField4 l z)) ∧
    (covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) z (coordField4 v₀ z)
        (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) =
      covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) z (coordField4 v₀ z)
        (coordField4 l z) (coordField4 m z) (coordField4 i z) (coordField4 j z)) := by
  let g := prmMetric w hw_smooth hw_indep_r p hp
  have heq : ∀ a b c d : Fin 4,
      covDeriv04 g (riemannTensor04 g) z (coordField4 v₀ z)
        (coordField4 a z) (coordField4 b z) (coordField4 c z) (coordField4 d z) =
      partialDeriv v₀ (fun y ↦ prmRiemannEntry w y a b c d) z.1 -
        ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
          (-2) z.1 k v₀ a * prmRiemannEntry w z.1 k b c d -
        ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
          (-2) z.1 k v₀ b * prmRiemannEntry w z.1 a k c d -
        ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
          (-2) z.1 k v₀ c * prmRiemannEntry w z.1 a b k d -
        ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
          (-2) z.1 k v₀ d * prmRiemannEntry w z.1 a b c k := fun a b c d ↦ by
    dsimp only [g]
    rw [prmMetric_def, covDeriv04_gprm_coordField4 _ _ _ _ (prmRiemannEntry w)
      (fun y p₁ p₂ p₃ p₄ ↦ by
        rw [← prmMetric_def]
        exact riemannTensor04_prmMetric_eq w hw_smooth hw_indep_r p hp y p₁ p₂ p₃ p₄)
      (fun p₁ p₂ p₃ p₄ ↦ differentiableAt_prmRiemannEntry w hw_smooth hw_indep_r z.2
        p₁ p₂ p₃ p₄)]
  have hs1 : ∀ a b c d : Fin 4, prmRiemannEntry w z.1 a b c d = -prmRiemannEntry w z.1 b a c d :=
    fun a b c d ↦ by simp only [prmRiemannEntry_def]; ring
  have hs2 : ∀ a b c d : Fin 4, prmRiemannEntry w z.1 a b c d = -prmRiemannEntry w z.1 a b d c :=
    fun a b c d ↦ by simp only [prmRiemannEntry_def]; ring
  have hs3 : ∀ a b c d : Fin 4, prmRiemannEntry w z.1 a b c d = prmRiemannEntry w z.1 c d a b :=
    fun a b c d ↦ by
      rw [← riemannTensor04_prmMetric_eq w hw_smooth hw_indep_r p hp z,
        ← riemannTensor04_prmMetric_eq w hw_smooth hw_indep_r p hp z]
      exact riemannTensor04_swap_pairs _ z _ _ _ _
  have hpd1 : partialDeriv v₀ (fun y ↦ prmRiemannEntry w y i j l m) z.1 =
      -partialDeriv v₀ (fun y ↦ prmRiemannEntry w y j i l m) z.1 := by
    have h : (fun y ↦ prmRiemannEntry w y i j l m) = fun y ↦ -prmRiemannEntry w y j i l m :=
      funext fun y ↦ by simp only [prmRiemannEntry_def]; ring
    rw [h, partialDeriv_neg (differentiableAt_prmRiemannEntry w hw_smooth hw_indep_r z.2
      j i l m)]
  have hpd2 : partialDeriv v₀ (fun y ↦ prmRiemannEntry w y i j l m) z.1 =
      -partialDeriv v₀ (fun y ↦ prmRiemannEntry w y i j m l) z.1 := by
    have h : (fun y ↦ prmRiemannEntry w y i j l m) = fun y ↦ -prmRiemannEntry w y i j m l :=
      funext fun y ↦ by simp only [prmRiemannEntry_def]; ring
    rw [h, partialDeriv_neg (differentiableAt_prmRiemannEntry w hw_smooth hw_indep_r z.2
      i j m l)]
  have hpd3 : partialDeriv v₀ (fun y ↦ prmRiemannEntry w y i j l m) z.1 =
      partialDeriv v₀ (fun y ↦ prmRiemannEntry w y l m i j) z.1 := by
    have h : (fun y ↦ prmRiemannEntry w y i j l m) = fun y ↦ prmRiemannEntry w y l m i j :=
      funext fun y ↦ by
        simp only [prmRiemannEntry_def]
        have swap : ∀ a b c d, prmRiemannBasic w y a b c d = prmRiemannBasic w y c d a b :=
          fun a b c d ↦ by
            by_cases h0 : a = 0 ∧ c = 0
            · rcases h0 with ⟨rfl, rfl⟩; simp only [prmRiemannBasic_def, and_self, ↓reduceIte]
              fin_cases b <;> fin_cases d <;> rfl
            · have h0' : ¬(c = 0 ∧ a = 0) := fun ⟨hc, ha⟩ ↦ h0 ⟨ha, hc⟩
              simp [prmRiemannBasic_def, h0, h0']
        rw [swap i j l m, swap j i l m, swap i j m l, swap j i m l]
        ring
    rw [h]
  refine ⟨?_, ?_, ?_⟩
  · rw [heq i j l m, heq j i l m, hpd1]
    simp_rw [hs1 _ i l m, hs1 j _ l m, hs1 i j _ m, hs1 i j l _]
    simp only [mul_neg, Finset.sum_neg_distrib]; ring
  · rw [heq i j l m, heq i j m l, hpd2]
    simp_rw [hs2 _ j l m, hs2 i _ l m, hs2 i j _ l, hs2 i j m _]
    simp only [mul_neg, Finset.sum_neg_distrib]; ring
  · rw [heq i j l m, heq l m i j, hpd3]
    simp_rw [hs3 _ j l m, hs3 i _ l m, hs3 i j _ m, hs3 i j l _]; ring

private theorem prmRiemannEntry_zero_of (y : Coord4) {i j l m : Fin 4}
    (h : (i ≠ 0 ∧ j ≠ 0) ∨ (l ≠ 0 ∧ m ≠ 0)) : prmRiemannEntry w y i j l m = 0 := by
  have hb : ∀ a b c d : Fin 4, ((a ≠ 0 ∧ b ≠ 0) ∨ (c ≠ 0 ∧ d ≠ 0)) →
      prmRiemannBasic w y a b c d = 0 := fun a b c d h' ↦ by
    have hn : ¬(a = 0 ∧ c = 0) := fun ⟨ha, hc⟩ ↦ h'.elim (fun h1 ↦ h1.1 ha) (fun h2 ↦ h2.1 hc)
    simp [prmRiemannBasic_def, hn]
  simp only [prmRiemannEntry_def, hb i j l m h,
    hb j i l m (h.elim (fun h1 ↦ Or.inl ⟨h1.2, h1.1⟩) Or.inr),
    hb i j m l (h.elim Or.inl (fun h2 ↦ Or.inr ⟨h2.2, h2.1⟩)),
    hb j i m l (h.elim (fun h1 ↦ Or.inl ⟨h1.2, h1.1⟩) (fun h2 ↦ Or.inr ⟨h2.2, h2.1⟩))]
  ring

private theorem prmNablaREntry_of_ord (v₀ : Fin 4) (z : Coord4) {a b c d : Fin 4}
    (hab : a < b) (hcd : c < d) (hord : a < c ∨ (a = c ∧ b ≤ d)) :
    prmNablaREntry w p v₀ z a b c d = prmNablaROrdered w p v₀ z a b c d := by
  rw [prmNablaREntry_def]
  have hnot : ¬(a = b ∨ c = d) := not_or.mpr ⟨hab.ne, hcd.ne⟩
  have hnotsw : ¬(c < a ∨ (c = a ∧ d < b)) := by
    rcases hord with h1 | ⟨rfl, h2⟩
    · exact not_or.mpr ⟨not_lt_of_gt h1, fun ⟨he, _⟩ ↦ h1.ne he.symm⟩
    · exact not_or.mpr ⟨lt_irrefl a, fun ⟨_, hl⟩ ↦ not_lt_of_ge h2 hl⟩
  simp only [hnot, ↓reduceIte, min_eq_left hab.le, max_eq_right hab.le,
    min_eq_left hcd.le, max_eq_right hcd.le, hnotsw, hab, hcd, one_mul]

private theorem sum_prmChristoffel (v₀ : Fin 4) (z : Coord4) (a : Fin 4) (F : Fin 4 → ℝ) :
    ∑ k : Fin 4, prmChristoffelEntry w p z k v₀ a * F k =
      match v₀, a with
      | 0, 0 => (p ^ 2 * z 1 / z 2 ^ 2) * F 0 +
          (z 2 * pd [0] w z / 2 + p ^ 2 * z 1 * pd [2] w z - p ^ 4 * z 1 ^ 3 / z 2 ^ 4) * F 1 +
          (p ^ 2 * (w z + z 2 * pd [2] w z) / 2 - p ^ 4 * z 1 ^ 2 / z 2 ^ 3) * F 2 +
          (p ^ 2 * z 2 * pd [3] w z / 2) * F 3
      | 0, 1 => (p ^ 2 * z 1 / z 2 ^ 2) * F 1 + (p ^ 2 / z 2) * F 2
      | 0, 2 => (1 / z 2) * F 0 +
          ((z 2 * pd [2] w z - w z) / 2 - 2 * p ^ 2 * z 1 ^ 2 / z 2 ^ 3) * F 1 +
          (-2 * p ^ 2 * z 1 / z 2 ^ 2) * F 2
      | 0, 3 => (z 2 * pd [3] w z / 2) * F 1
      | 1, 0 => (p ^ 2 * z 1 / z 2 ^ 2) * F 1 + (p ^ 2 / z 2) * F 2
      | 1, 2 => -(1 / z 2) * F 1
      | 2, 0 => (1 / z 2) * F 0 +
          ((z 2 * pd [2] w z - w z) / 2 - 2 * p ^ 2 * z 1 ^ 2 / z 2 ^ 3) * F 1 +
          (-2 * p ^ 2 * z 1 / z 2 ^ 2) * F 2
      | 2, 1 => -(1 / z 2) * F 1
      | 2, 2 => (2 * z 1 / z 2 ^ 2) * F 1
      | 3, 0 => (z 2 * pd [3] w z / 2) * F 1
      | _, _ => 0 := by
  rw [Fin.sum_univ_four]
  fin_cases v₀ <;> fin_cases a <;> simp [prmChristoffelEntry_def]

private theorem mem_ord_0bcd {b c d : Fin 4}
    (hb : 0 < b) (hcd : c < d) (hord : 0 < c ∨ b ≤ d) :
    (b = 1 ∧ c = 0 ∧ d = 1) ∨ (b = 1 ∧ c = 0 ∧ d = 2) ∨ (b = 1 ∧ c = 0 ∧ d = 3) ∨
    (b = 1 ∧ c = 1 ∧ d = 2) ∨ (b = 1 ∧ c = 1 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 3) ∨
    (b = 2 ∧ c = 0 ∧ d = 2) ∨ (b = 2 ∧ c = 0 ∧ d = 3) ∨ (b = 2 ∧ c = 1 ∧ d = 2) ∨
    (b = 2 ∧ c = 1 ∧ d = 3) ∨ (b = 2 ∧ c = 2 ∧ d = 3) ∨ (b = 3 ∧ c = 0 ∧ d = 3) ∨
    (b = 3 ∧ c = 1 ∧ d = 2) ∨ (b = 3 ∧ c = 1 ∧ d = 3) ∨ (b = 3 ∧ c = 2 ∧ d = 3) := by
  fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first | exact absurd hb (by decide) | exact absurd hcd (by decide) |
      exact absurd hord (by decide) | simp

private theorem eq_on_ord_0bcd (F G : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h101 : F 1 0 1 = G 1 0 1) (h102 : F 1 0 2 = G 1 0 2) (h103 : F 1 0 3 = G 1 0 3)
    (h112 : F 1 1 2 = G 1 1 2) (h113 : F 1 1 3 = G 1 1 3) (h123 : F 1 2 3 = G 1 2 3)
    (h202 : F 2 0 2 = G 2 0 2) (h203 : F 2 0 3 = G 2 0 3) (h212 : F 2 1 2 = G 2 1 2)
    (h213 : F 2 1 3 = G 2 1 3) (h223 : F 2 2 3 = G 2 2 3) (h303 : F 3 0 3 = G 3 0 3)
    (h312 : F 3 1 2 = G 3 1 2) (h313 : F 3 1 3 = G 3 1 3) (h323 : F 3 2 3 = G 3 2 3)
    {b c d : Fin 4} (hb : 0 < b) (hcd : c < d) (hord : 0 < c ∨ b ≤ d) :
    F b c d = G b c d := by
  rcases mem_ord_0bcd hb hcd hord with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rcases h with ⟨rfl, rfl, rfl⟩ <;> assumption

private def prmNablaRA0Lhs (z : Coord4) (v₀ b c d : Fin 4) : ℝ :=
  prmRiemannBasicDeriv w v₀ z 0 b c d - prmRiemannBasicDeriv w v₀ z b 0 c d -
    prmRiemannBasicDeriv w v₀ z 0 b d c + prmRiemannBasicDeriv w v₀ z b 0 d c -
    ∑ k : Fin 4, prmChristoffelEntry w p z k v₀ 0 * prmRiemannEntry w z k b c d -
    ∑ k : Fin 4, prmChristoffelEntry w p z k v₀ b * prmRiemannEntry w z 0 k c d -
    ∑ k : Fin 4, prmChristoffelEntry w p z k v₀ c * prmRiemannEntry w z 0 b k d -
    ∑ k : Fin 4, prmChristoffelEntry w p z k v₀ d * prmRiemannEntry w z 0 b c k

private theorem covDeriv04_prm_riemann_a0_lhs
    (z : halfSpace4) (v₀ b c d : Fin 4) :
    partialDeriv v₀ (fun y ↦ prmRiemannEntry w y 0 b c d) z.1 -
      ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
        (-2) z.1 k v₀ 0 * prmRiemannEntry w z.1 k b c d -
      ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
        (-2) z.1 k v₀ b * prmRiemannEntry w z.1 0 k c d -
      ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
        (-2) z.1 k v₀ c * prmRiemannEntry w z.1 0 b k d -
      ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
        (-2) z.1 k v₀ d * prmRiemannEntry w z.1 0 b c k =
    prmNablaRA0Lhs w p z.1 v₀ b c d := by
  rw [partialDeriv_prmRiemannEntry w hw_smooth hw_indep_r z.2]
  simp_rw [gprmChristoffelCoeff_prm_eq w hw_smooth hw_indep_r p hp z.2, prmNablaRA0Lhs]

private theorem covDeriv04_prm_riemann_a0_v0
    (z : halfSpace4) {b c d : Fin 4} (hb : 0 < b) (hcd : c < d) (hord : 0 < c ∨ b ≤ d) :
    partialDeriv 0 (fun y ↦ prmRiemannEntry w y 0 b c d) z.1 -
      ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
        (-2) z.1 k 0 0 * prmRiemannEntry w z.1 k b c d -
      ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
        (-2) z.1 k 0 b * prmRiemannEntry w z.1 0 k c d -
      ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
        (-2) z.1 k 0 c * prmRiemannEntry w z.1 0 b k d -
      ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
        (-2) z.1 k 0 d * prmRiemannEntry w z.1 0 b c k =
    prmNablaROrdered w p 0 z.1 0 b c d := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  have ⟨_h32, h220, h230, _h320, h330, _⟩ := prm_pd_w_symm_table w hw_smooth hw_indep_r z.2
  rw [covDeriv04_prm_riemann_a0_lhs]
  refine eq_on_ord_0bcd (prmNablaRA0Lhs w p z.1 0) (prmNablaROrdered w p 0 z.1 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hb hcd hord <;>
    (simp only [prmNablaRA0Lhs, sum_prmChristoffel, prmRiemannBasicDeriv, prmRiemannEntry_def,
      prmRiemannBasic_def, prmNablaROrdered, Fin.reduceEq, and_self, and_false, false_and,
      ↓reduceIte, h220, h230, h330]; field_simp [hx0, hp]; ring)

private theorem covDeriv04_prm_riemann_a0_v1
    (z : halfSpace4) {b c d : Fin 4} (hb : 0 < b) (hcd : c < d) (hord : 0 < c ∨ b ≤ d) :
    partialDeriv 1 (fun y ↦ prmRiemannEntry w y 0 b c d) z.1 -
      ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
        (-2) z.1 k 1 0 * prmRiemannEntry w z.1 k b c d -
      ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
        (-2) z.1 k 1 b * prmRiemannEntry w z.1 0 k c d -
      ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
        (-2) z.1 k 1 c * prmRiemannEntry w z.1 0 b k d -
      ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
        (-2) z.1 k 1 d * prmRiemannEntry w z.1 0 b c k =
    prmNablaROrdered w p 1 z.1 0 b c d := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  have ⟨_h32, _h220, _h230, _h320, _h330, _h232, _h322, _h323, _h332, h221, h231, _h321, h331⟩ :=
    prm_pd_w_symm_table w hw_smooth hw_indep_r z.2
  rw [covDeriv04_prm_riemann_a0_lhs]
  refine eq_on_ord_0bcd (prmNablaRA0Lhs w p z.1 1) (prmNablaROrdered w p 1 z.1 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hb hcd hord <;>
    (simp only [prmNablaRA0Lhs, sum_prmChristoffel, prmRiemannBasicDeriv, prmRiemannEntry_def,
      prmRiemannBasic_def, prmNablaROrdered, Fin.reduceEq, and_self, and_false, false_and,
      ↓reduceIte, h221, h231, h331]; field_simp [hx0, hp]; ring)

private theorem covDeriv04_prm_riemann_a0_v2
    (z : halfSpace4) {b c d : Fin 4} (hb : 0 < b) (hcd : c < d) (hord : 0 < c ∨ b ≤ d) :
    partialDeriv 2 (fun y ↦ prmRiemannEntry w y 0 b c d) z.1 -
      ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
        (-2) z.1 k 2 0 * prmRiemannEntry w z.1 k b c d -
      ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
        (-2) z.1 k 2 b * prmRiemannEntry w z.1 0 k c d -
      ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
        (-2) z.1 k 2 c * prmRiemannEntry w z.1 0 b k d -
      ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
        (-2) z.1 k 2 d * prmRiemannEntry w z.1 0 b c k =
    prmNablaROrdered w p 2 z.1 0 b c d := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  have ⟨_h32, _h220, _h230, _h320, _h330, h232, _h322, _h323, h332, _h221, _h231, _h321, _h331⟩ :=
    prm_pd_w_symm_table w hw_smooth hw_indep_r z.2
  rw [covDeriv04_prm_riemann_a0_lhs]
  refine eq_on_ord_0bcd (prmNablaRA0Lhs w p z.1 2) (prmNablaROrdered w p 2 z.1 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hb hcd hord <;>
    (simp only [prmNablaRA0Lhs, sum_prmChristoffel, prmRiemannBasicDeriv, prmRiemannEntry_def,
      prmRiemannBasic_def, prmNablaROrdered, Fin.reduceEq, and_self, and_false, false_and,
      ↓reduceIte, h232, h332]; field_simp [hx0, hp]; ring)

private theorem covDeriv04_prm_riemann_a0_v3
    (z : halfSpace4) {b c d : Fin 4} (hb : 0 < b) (hcd : c < d) (hord : 0 < c ∨ b ≤ d) :
    partialDeriv 3 (fun y ↦ prmRiemannEntry w y 0 b c d) z.1 -
      ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
        (-2) z.1 k 3 0 * prmRiemannEntry w z.1 k b c d -
      ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
        (-2) z.1 k 3 b * prmRiemannEntry w z.1 0 k c d -
      ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
        (-2) z.1 k 3 c * prmRiemannEntry w z.1 0 b k d -
      ∑ k : Fin 4, gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
        (-2) z.1 k 3 d * prmRiemannEntry w z.1 0 b c k =
    prmNablaROrdered w p 3 z.1 0 b c d := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  rw [covDeriv04_prm_riemann_a0_lhs]
  refine eq_on_ord_0bcd (prmNablaRA0Lhs w p z.1 3) (prmNablaROrdered w p 3 z.1 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hb hcd hord <;>
    (simp only [prmNablaRA0Lhs, sum_prmChristoffel, prmRiemannBasicDeriv, prmRiemannEntry_def,
      prmRiemannBasic_def, prmNablaROrdered, Fin.reduceEq, and_self, and_false, false_and,
      ↓reduceIte]; field_simp [hx0, hp]; ring)

/-- Complete `∇R` covariant derivative table for the pure radiation metric `\eqref{prm}`
(`main.tex`, Section 3, lines 275–277). -/
theorem covDeriv04_prm_riemann_eq (z : halfSpace4) (v₀ i j l m : Fin 4) :
    covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) z (coordField4 v₀ z)
        (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) =
      prmNablaREntry w p v₀ z.1 i j l m := by
  have hsym := covDeriv04_prm_riemann_symms w hw_smooth hw_indep_r p hp z v₀
  refine covDeriv04_gprm_symm_reduction
    (fun a b c d ↦ (hsym a b c d).1) (fun a b c d ↦ (hsym a b c d).2.1)
    (fun a b c d ↦ (hsym a b c d).2.2)
    (prmNablaREntry_antisymm_first w p v₀ z.1) (prmNablaREntry_antisymm_last w p v₀ z.1)
    (prmNablaREntry_swap_pairs w p v₀ z.1) ?_ i j l m
  intro a b c d hab hcd hord
  rw [prmMetric_def, covDeriv04_gprm_coordField4 _ _ _ _ (prmRiemannEntry w)
    (fun y p₁ p₂ p₃ p₄ ↦ by
      rw [← prmMetric_def]
      exact riemannTensor04_prmMetric_eq w hw_smooth hw_indep_r p hp y p₁ p₂ p₃ p₄)
    (fun p₁ p₂ p₃ p₄ ↦ differentiableAt_prmRiemannEntry w hw_smooth hw_indep_r z.2
      p₁ p₂ p₃ p₄),
    prmNablaREntry_of_ord w p v₀ z.1 hab hcd hord]
  by_cases ha0 : a = 0
  · subst ha0
    have hord' : 0 < c ∨ b ≤ d := by
      rcases hord with h | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
    fin_cases v₀ <;> dsimp only
    · exact covDeriv04_prm_riemann_a0_v0 w hw_smooth hw_indep_r p hp z hab hcd hord'
    · exact covDeriv04_prm_riemann_a0_v1 w hw_smooth hw_indep_r p hp z hab hcd hord'
    · exact covDeriv04_prm_riemann_a0_v2 w hw_smooth hw_indep_r p hp z hab hcd hord'
    · exact covDeriv04_prm_riemann_a0_v3 w hw_smooth hw_indep_r p hp z hab hcd hord'
  · have hb0 : b ≠ 0 := fun h ↦ Fin.not_lt_zero _ (h ▸ hab)
    have hc0 : c ≠ 0 := by
      intro h; subst h
      rcases hord with h1 | ⟨rfl, _⟩
      · exact Fin.not_lt_zero _ h1
      · exact ha0 rfl
    have hd0 : d ≠ 0 := fun h ↦ Fin.not_lt_zero _ (h ▸ hcd)
    have hfn : (fun y ↦ prmRiemannEntry w y a b c d) = fun _ ↦ 0 :=
      funext fun y ↦ prmRiemannEntry_zero_of w y (Or.inl ⟨ha0, hb0⟩)
    have hpd0 : partialDeriv v₀ (fun y ↦ prmRiemannEntry w y a b c d) z.1 = 0 := by
      rw [hfn, partialDeriv_const]
    simp_rw [prmRiemannEntry_zero_of w z.1 (Or.inr ⟨hc0, hd0⟩),
      prmRiemannEntry_zero_of w z.1 (Or.inl ⟨ha0, hb0⟩)]
    rw [hpd0]
    simp [prmNablaROrdered, ha0]

/-- Explicit `∇S` component table `S_{ij, v₀}` for the pure radiation metric `\eqref{prm}`
(`main.tex`, Section 3, lines 279–281). -/
def prmNablaSEntry (v₀ : Fin 4) (z : Coord4) (i j : Fin 4) : ℝ :=
  match v₀, i, j with
  | 0, 0, 0 => p ^ 2 * (-(z 2 ^ 2 * pd [0, 3, 3] w z) - z 2 ^ 2 * pd [0, 2, 2] w z +
      2 * p ^ 2 * z 1 * pd [2, 2] w z + 2 * p ^ 2 * z 1 * pd [3, 3] w z) / (2 * z 2)
  | 2, 0, 0 =>
      p ^ 2 * (-(pd [2, 2, 2] w z * z 2) - pd [2, 3, 3] w z * z 2 +
        pd [2, 2] w z + pd [3, 3] w z) / 2
  | 3, 0, 0 => -(p ^ 2 * (pd [2, 2, 3] w z + pd [3, 3, 3] w z) * z 2 / 2)
  | 0, 0, 2 | 0, 2, 0 => p ^ 2 * (pd [2, 2] w z + pd [3, 3] w z) / 2
  | _, _, _ => 0

theorem prmNablaSEntry_def (v₀ : Fin 4) (z : Coord4) (i j : Fin 4) :
    prmNablaSEntry w p v₀ z i j =
      match v₀, i, j with
      | 0, 0, 0 => p ^ 2 * (-(z 2 ^ 2 * pd [0, 3, 3] w z) - z 2 ^ 2 * pd [0, 2, 2] w z +
          2 * p ^ 2 * z 1 * pd [2, 2] w z + 2 * p ^ 2 * z 1 * pd [3, 3] w z) / (2 * z 2)
      | 2, 0, 0 =>
          p ^ 2 * (-(pd [2, 2, 2] w z * z 2) - pd [2, 3, 3] w z * z 2 +
            pd [2, 2] w z + pd [3, 3] w z) / 2
      | 3, 0, 0 => -(p ^ 2 * (pd [2, 2, 3] w z + pd [3, 3, 3] w z) * z 2 / 2)
      | 0, 0, 2 | 0, 2, 0 => p ^ 2 * (pd [2, 2] w z + pd [3, 3] w z) / 2
      | _, _, _ => 0 := by rfl

/-- Complete `∇S` covariant derivative table for the pure radiation metric `\eqref{prm}`
(`main.tex`, Section 3, lines 279–281). -/
theorem covDeriv02_prm_ricci_eq (z : halfSpace4) (v₀ i j : Fin 4) :
    covDeriv02 (prmMetric w hw_smooth hw_indep_r p hp)
        (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) z (coordField4 v₀ z)
        (coordField4 i z) (coordField4 j z) =
      prmNablaSEntry w p v₀ z.1 i j := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  rw [prmMetric_def, covDeriv02_gprm_coordField4 _ _ _ _ (prmRicciEntry w p)
    (fun y p₁ p₂ ↦ by
      rw [← prmMetric_def]
      exact ricciTensor02_prmMetric_eq w hw_smooth hw_indep_r p hp y p₁ p₂)
    (fun p₁ p₂ ↦ differentiableAt_prmRicciEntry w hw_smooth hw_indep_r p z.2 p₁ p₂)]
  simp_rw [gprmChristoffelCoeff_prm_eq w hw_smooth hw_indep_r p hp z.2]
  have ⟨_h32, h220, _h230, _h320, h330, _h232, _h322, _h323, h332, h221, _h231, _h321, h331⟩ :=
    prm_pd_w_symm_table w hw_smooth hw_indep_r z.2
  have hpd00 : partialDeriv v₀ (fun y ↦ prmRicciEntry w p y 0 0) z.1 =
      -(p ^ 2 * ((match v₀ with | 2 => (1 : ℝ) | _ => 0) * (pd [2, 2] w z.1 + pd [3, 3] w z.1) +
        (pd [2, 2, v₀] w z.1 + pd [3, 3, v₀] w z.1) * z.1 2) / 2) := by
    have hfn : (fun y ↦ prmRicciEntry w p y 0 0) =
        fun y ↦ (-(p ^ 2 / 2)) * ((pd [2, 2] w y + pd [3, 3] w y) * y 2) :=
      funext fun y ↦ by simp only [prmRicciEntry_def, and_self, ↓reduceIte]; ring
    have hd22 := prm_differentiableAt_pd_w w hw_smooth hw_indep_r [2, 2] z.2
    have hd33 := prm_differentiableAt_pd_w w hw_smooth hw_indep_r [3, 3] z.2
    have hsum : DifferentiableAt ℝ (fun y ↦ pd [2, 2] w y + pd [3, 3] w y) z.1 := hd22.add hd33
    have hmul : DifferentiableAt ℝ (fun y ↦ (pd [2, 2] w y + pd [3, 3] w y) * y 2) z.1 :=
      hsum.mul (differentiableAt_proj 2 z.1)
    rw [hfn, partialDeriv_const_mul hmul (-(p ^ 2 / 2)) v₀,
      partialDeriv_mul hsum (differentiableAt_proj 2 z.1) v₀,
      partialDeriv_add hd22 hd33 v₀, partialDeriv_proj v₀ 2 z.1]
    simp only [partialDeriv_pd, List.cons_append, List.nil_append]
    fin_cases v₀ <;> simp <;> ring
  have hpd0 : ∀ a b : Fin 4, ¬(a = 0 ∧ b = 0) →
      partialDeriv v₀ (fun y ↦ prmRicciEntry w p y a b) z.1 = 0 := fun a b h ↦ by
    have hfn : (fun y ↦ prmRicciEntry w p y a b) = fun _ ↦ 0 :=
      funext fun y ↦ by simp only [prmRicciEntry_def, h, ↓reduceIte]
    rw [hfn, partialDeriv_const]
  have hsum_l : ∀ u b : Fin 4,
      ∑ k : Fin 4, prmChristoffelEntry w p z.1 k v₀ u * prmRicciEntry w p z.1 k b =
        if b = 0 then prmChristoffelEntry w p z.1 0 v₀ u *
          -(p ^ 2 * (pd [2, 2] w z.1 + pd [3, 3] w z.1) * z.1 2 / 2) else 0 :=
    fun u b ↦ by
      rw [Fin.sum_univ_four]
      fin_cases b <;> simp [prmRicciEntry_def]
  have hsum_r : ∀ u a : Fin 4,
      ∑ k : Fin 4, prmChristoffelEntry w p z.1 k v₀ u * prmRicciEntry w p z.1 a k =
        if a = 0 then prmChristoffelEntry w p z.1 0 v₀ u *
          -(p ^ 2 * (pd [2, 2] w z.1 + pd [3, 3] w z.1) * z.1 2 / 2) else 0 :=
    fun u a ↦ by
      rw [Fin.sum_univ_four]
      fin_cases a <;> simp [prmRicciEntry_def]
  simp_rw [hsum_l, hsum_r]
  by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
  · subst hi0; subst hj0; rw [hpd00]; simp only [↓reduceIte]
    fin_cases v₀ <;> dsimp only <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        prmChristoffelEntry_def, prmNablaSEntry] <;>
      ((try rw [h220]); (try rw [h330]); (try rw [h221]); (try rw [h331]); (try rw [h332]);
       field_simp [hx0, hp]; ring)
  · subst hi0; rw [hpd0 0 j (fun ⟨_, h⟩ ↦ hj0 h)]; simp only [hj0, ↓reduceIte]
    fin_cases j <;> dsimp only <;> try exact absurd rfl hj0
    all_goals fin_cases v₀ <;> dsimp only <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        prmChristoffelEntry_def, prmNablaSEntry] <;>
      (field_simp [hx0, hp]; ring)
  · subst hj0; rw [hpd0 i 0 (fun ⟨h, _⟩ ↦ hi0 h)]; simp only [hi0, ↓reduceIte]
    fin_cases i <;> dsimp only <;> try exact absurd rfl hi0
    all_goals fin_cases v₀ <;> dsimp only <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        prmChristoffelEntry_def, prmNablaSEntry] <;>
      (field_simp [hx0, hp]; ring)
  · rw [hpd0 i j (fun ⟨h, _⟩ ↦ hi0 h)]; simp only [hi0, hj0, ↓reduceIte]
    have hNS0 : prmNablaSEntry w p v₀ z.1 i j = 0 := by
      fin_cases v₀ <;> fin_cases i <;> fin_cases j <;> dsimp only <;>
        first | exact absurd rfl hi0 | exact absurd rfl hj0 | rfl
    rw [hNS0]; ring

/-- Ordered 13 independent nonzero components of `∇C` for `\eqref{prm}` (`main.tex` L283–288).
-/
def prmNablaCOrdered (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) : ℝ :=
  if i = 0 then
    match v₀ with
    | 0 => match j, l, m with
      | 1, 0, 2 => p ^ 2 * (pd [2, 2] w z - pd [3, 3] w z) / 4
      | 1, 0, 3 => p ^ 2 * pd [2, 3] w z / 2
      | 2, 0, 2 => -(-(z 2 ^ 2 * pd [0, 3, 3] w z) + z 2 ^ 2 * pd [0, 2, 2] w z +
          2 * p ^ 2 * z 1 * pd [2, 2] w z - 2 * p ^ 2 * z 1 * pd [3, 3] w z) / (4 * z 2)
      | 2, 0, 3 => -(pd [0, 2, 3] w z * z 2 / 2)
      | 2, 2, 3 => pd [2, 3] w z / 2
      | 3, 0, 3 => -(z 2 ^ 2 * pd [0, 3, 3] w z - z 2 ^ 2 * pd [0, 2, 2] w z +
          2 * p ^ 2 * z 1 * pd [2, 2] w z - 2 * p ^ 2 * z 1 * pd [3, 3] w z) / (4 * z 2)
      | 3, 2, 3 => -((pd [2, 2] w z - pd [3, 3] w z) / 4)
      | _, _, _ => 0
    | 2 => match j, l, m with
      | 2, 0, 2 => (-(pd [2, 2, 2] w z * z 2) + pd [2, 3, 3] w z * z 2 +
          pd [2, 2] w z - pd [3, 3] w z) / 4
      | 2, 0, 3 => (pd [2, 3] w z - pd [2, 2, 3] w z * z 2) / 2
      | 3, 0, 3 => -((-(pd [2, 2, 2] w z * z 2) + pd [2, 3, 3] w z * z 2 +
          pd [2, 2] w z - pd [3, 3] w z) / 4)
      | _, _, _ => 0
    | 3 => match j, l, m with
      | 2, 0, 2 => -((pd [2, 2, 3] w z - pd [3, 3, 3] w z) * z 2 / 4)
      | 2, 0, 3 => -(pd [2, 3, 3] w z * z 2 / 2)
      | 3, 0, 3 => (pd [2, 2, 3] w z - pd [3, 3, 3] w z) * z 2 / 4
      | _, _, _ => 0
    | _ => 0
  else 0

theorem prmNablaCOrdered_def (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) :
    prmNablaCOrdered w p v₀ z i j l m =
      if i = 0 then
        match v₀ with
        | 0 => match j, l, m with
          | 1, 0, 2 => p ^ 2 * (pd [2, 2] w z - pd [3, 3] w z) / 4
          | 1, 0, 3 => p ^ 2 * pd [2, 3] w z / 2
          | 2, 0, 2 => -(-(z 2 ^ 2 * pd [0, 3, 3] w z) + z 2 ^ 2 * pd [0, 2, 2] w z +
              2 * p ^ 2 * z 1 * pd [2, 2] w z - 2 * p ^ 2 * z 1 * pd [3, 3] w z) / (4 * z 2)
          | 2, 0, 3 => -(pd [0, 2, 3] w z * z 2 / 2)
          | 2, 2, 3 => pd [2, 3] w z / 2
          | 3, 0, 3 => -(z 2 ^ 2 * pd [0, 3, 3] w z - z 2 ^ 2 * pd [0, 2, 2] w z +
              2 * p ^ 2 * z 1 * pd [2, 2] w z - 2 * p ^ 2 * z 1 * pd [3, 3] w z) / (4 * z 2)
          | 3, 2, 3 => -((pd [2, 2] w z - pd [3, 3] w z) / 4)
          | _, _, _ => 0
        | 2 => match j, l, m with
          | 2, 0, 2 => (-(pd [2, 2, 2] w z * z 2) + pd [2, 3, 3] w z * z 2 +
              pd [2, 2] w z - pd [3, 3] w z) / 4
          | 2, 0, 3 => (pd [2, 3] w z - pd [2, 2, 3] w z * z 2) / 2
          | 3, 0, 3 => -((-(pd [2, 2, 2] w z * z 2) + pd [2, 3, 3] w z * z 2 +
              pd [2, 2] w z - pd [3, 3] w z) / 4)
          | _, _, _ => 0
        | 3 => match j, l, m with
          | 2, 0, 2 => -((pd [2, 2, 3] w z - pd [3, 3, 3] w z) * z 2 / 4)
          | 2, 0, 3 => -(pd [2, 3, 3] w z * z 2 / 2)
          | 3, 0, 3 => (pd [2, 2, 3] w z - pd [3, 3, 3] w z) * z 2 / 4
          | _, _, _ => 0
        | _ => 0
      else 0 := by rfl

/-- Full `(0, 5)` component table `C_{ijlm, v₀}` for the pure radiation metric `\eqref{prm}`. -/
def prmNablaCEntry (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) : ℝ :=
  if i = j ∨ l = m then 0
  else
    let a := min i j; let b := max i j; let s1 : ℝ := if i < j then 1 else -1
    let c := min l m; let d := max l m; let s2 : ℝ := if l < m then 1 else -1
    if c < a ∨ (c = a ∧ d < b) then s1 * s2 * prmNablaCOrdered w p v₀ z c d a b
    else s1 * s2 * prmNablaCOrdered w p v₀ z a b c d

theorem prmNablaCEntry_def (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) :
    prmNablaCEntry w p v₀ z i j l m =
      if i = j ∨ l = m then 0
      else
        let a := min i j; let b := max i j; let s1 : ℝ := if i < j then 1 else -1
        let c := min l m; let d := max l m; let s2 : ℝ := if l < m then 1 else -1
        if c < a ∨ (c = a ∧ d < b) then s1 * s2 * prmNablaCOrdered w p v₀ z c d a b
        else s1 * s2 * prmNablaCOrdered w p v₀ z a b c d := by rfl

private theorem prmNablaCEntry_antisymm_first (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) :
    prmNablaCEntry w p v₀ z i j l m = -prmNablaCEntry w p v₀ z j i l m :=
  orderedEntry_antisymm_first (prmNablaCOrdered w p v₀ z) i j l m

private theorem prmNablaCEntry_antisymm_last (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) :
    prmNablaCEntry w p v₀ z i j l m = -prmNablaCEntry w p v₀ z i j m l :=
  orderedEntry_antisymm_last (prmNablaCOrdered w p v₀ z) i j l m

private theorem prmNablaCEntry_swap_pairs (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) :
    prmNablaCEntry w p v₀ z i j l m = prmNablaCEntry w p v₀ z l m i j :=
  orderedEntry_swap_pairs (prmNablaCOrdered w p v₀ z) i j l m

private theorem covDeriv04_prm_conformal_formula (z : halfSpace4) (v₀ i j l m : Fin 4) :
    covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
        (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) z (coordField4 v₀ z)
        (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) =
      prmNablaREntry w p v₀ z.1 i j l m -
        ((1 / 2 : ℝ) * (prmMetricEntry w p z.1 i m * prmNablaSEntry w p v₀ z.1 j l) +
          (1 / 2 : ℝ) * (prmMetricEntry w p z.1 j l * prmNablaSEntry w p v₀ z.1 i m) +
          (-(1 / 2 : ℝ)) * (prmMetricEntry w p z.1 i l * prmNablaSEntry w p v₀ z.1 j m) +
          (-(1 / 2 : ℝ)) * (prmMetricEntry w p z.1 j m * prmNablaSEntry w p v₀ z.1 i l)) := by
  have hdim : (Module.finrank ℝ Coord4 : ℝ) = 4 := by exact_mod_cast finrank_coord4
  have hD : ∀ (y : halfSpace4) (a b c d : TangentSpace 𝓘(ℝ, Coord4) y),
      conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) y a b c d =
        riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) y a b c d -
          ((1 / 2 : ℝ) * (prmMetric w hw_smooth hw_indep_r p hp y a d *
              ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) y b c) +
            (1 / 2 : ℝ) * (prmMetric w hw_smooth hw_indep_r p hp y b c *
              ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) y a d) +
            (-(1 / 2 : ℝ)) * (prmMetric w hw_smooth hw_indep_r p hp y a c *
              ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) y b d) +
            (-(1 / 2 : ℝ)) * (prmMetric w hw_smooth hw_indep_r p hp y b d *
              ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) y a c)) := by
    intro y a b c d
    simp only [conformalCurvature04_apply, scalarCurv_prmMetric_eq_zero, hdim, zero_div, zero_mul,
      add_zero, LinearMap.BilinForm.kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply]
    ring
  rw [covDeriv04_of_R_sub_gS (prmMetric w hw_smooth hw_indep_r p hp)
      (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) (1 / 2) (1 / 2)
      (-(1 / 2)) (-(1 / 2)) hD (prmRiemannEntry w) (prmRicciEntry w p)
      (riemannTensor04_prmMetric_eq w hw_smooth hw_indep_r p hp)
      (differentiableAt_prmRiemannEntry w hw_smooth hw_indep_r z.2)
      (ricciTensor02_prmMetric_eq w hw_smooth hw_indep_r p hp)
      (differentiableAt_prmRicciEntry w hw_smooth hw_indep_r p z.2),
    covDeriv04_prm_riemann_eq]
  simp_rw [prmMetric_coordField4, covDeriv02_prm_ricci_eq]

private theorem prmNablaCEntry_of_ord (v₀ : Fin 4) (z : Coord4) {a b c d : Fin 4}
    (hab : a < b) (hcd : c < d) (hord : a < c ∨ (a = c ∧ b ≤ d)) :
    prmNablaCEntry w p v₀ z a b c d = prmNablaCOrdered w p v₀ z a b c d := by
  rw [prmNablaCEntry_def]
  have hnot : ¬(a = b ∨ c = d) := not_or.mpr ⟨hab.ne, hcd.ne⟩
  have hnotsw : ¬(c < a ∨ (c = a ∧ d < b)) := by
    rcases hord with h1 | ⟨rfl, h2⟩
    · exact not_or.mpr ⟨not_lt_of_gt h1, fun ⟨he, _⟩ ↦ h1.ne he.symm⟩
    · exact not_or.mpr ⟨lt_irrefl a, fun ⟨_, hl⟩ ↦ not_lt_of_ge h2 hl⟩
  simp only [hnot, ↓reduceIte, min_eq_left hab.le, max_eq_right hab.le,
    min_eq_left hcd.le, max_eq_right hcd.le, hnotsw, hab, hcd, one_mul]

private theorem prmNablaSEntry_zero_of_ne_zero (v₀ : Fin 4) (z : Coord4) {i j : Fin 4}
    (hi : i ≠ 0) (hj : j ≠ 0) : prmNablaSEntry w p v₀ z i j = 0 := by
  fin_cases i <;> fin_cases j <;> dsimp only
  all_goals first | exact absurd rfl hi | exact absurd rfl hj |
    (fin_cases v₀ <;> dsimp only <;> rfl)

private theorem prmNablaREntry_zero_of_all_ne_zero (v₀ : Fin 4) (z : Coord4)
    {a b c d : Fin 4} (ha : a ≠ 0) (_hb : b ≠ 0) (_hc : c ≠ 0) (_hd : d ≠ 0)
    (hab : a < b) (hcd : c < d) (hord : a < c ∨ (a = c ∧ b ≤ d)) :
    prmNablaREntry w p v₀ z a b c d = 0 := by
  rw [prmNablaREntry_of_ord w p v₀ z hab hcd hord]
  simp [prmNablaROrdered, ha]

private def prmNablaCA0Lhs (z : Coord4) (v₀ b c d : Fin 4) : ℝ :=
  prmNablaROrdered w p v₀ z 0 b c d -
    ((1 / 2 : ℝ) * (prmMetricEntry w p z 0 d * prmNablaSEntry w p v₀ z b c) +
      (1 / 2 : ℝ) * (prmMetricEntry w p z b c * prmNablaSEntry w p v₀ z 0 d) +
      -(1 / 2 : ℝ) * (prmMetricEntry w p z 0 c * prmNablaSEntry w p v₀ z b d) +
      -(1 / 2 : ℝ) * (prmMetricEntry w p z b d * prmNablaSEntry w p v₀ z 0 c))

include hp in
private theorem covDeriv04_prm_conformal_a0
    (z : halfSpace4) (v₀ : Fin 4) {b c d : Fin 4}
    (hb : 0 < b) (hcd : c < d) (hord : 0 < c ∨ b ≤ d) :
    prmNablaCA0Lhs w p z.1 v₀ b c d = prmNablaCOrdered w p v₀ z.1 0 b c d := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  fin_cases v₀ <;> dsimp only
  · refine eq_on_ord_0bcd (prmNablaCA0Lhs w p z.1 0) (prmNablaCOrdered w p 0 z.1 0)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hb hcd hord <;>
      (simp only [prmNablaCA0Lhs, ↓reduceIte, prmMetricEntry_def,
        prmNablaSEntry, prmNablaROrdered, prmNablaCOrdered]; field_simp [hx0, hp]; ring)
  · refine eq_on_ord_0bcd (prmNablaCA0Lhs w p z.1 1) (prmNablaCOrdered w p 1 z.1 0)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hb hcd hord <;>
      (simp only [prmNablaCA0Lhs, ↓reduceIte, prmMetricEntry_def,
        prmNablaSEntry, prmNablaROrdered, prmNablaCOrdered]; field_simp [hx0, hp]; ring)
  · refine eq_on_ord_0bcd (prmNablaCA0Lhs w p z.1 2) (prmNablaCOrdered w p 2 z.1 0)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hb hcd hord <;>
      (simp only [prmNablaCA0Lhs, ↓reduceIte, prmMetricEntry_def,
        prmNablaSEntry, prmNablaROrdered, prmNablaCOrdered]; field_simp [hx0, hp]; ring)
  · refine eq_on_ord_0bcd (prmNablaCA0Lhs w p z.1 3) (prmNablaCOrdered w p 3 z.1 0)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hb hcd hord <;>
      (simp only [prmNablaCA0Lhs, ↓reduceIte, prmMetricEntry_def,
        prmNablaSEntry, prmNablaROrdered, prmNablaCOrdered]; field_simp [hx0, hp]; ring)

/-- Complete `∇C` covariant derivative table for the pure radiation metric `\eqref{prm}`
(`main.tex`, Section 3, lines 283–288). -/
theorem covDeriv04_prm_conformal_eq (z : halfSpace4) (v₀ i j l m : Fin 4) :
    covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
        (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) z (coordField4 v₀ z)
        (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) =
      prmNablaCEntry w p v₀ z.1 i j l m := by
  have hs1 : ∀ a b c d : Fin 4,
      covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
          (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) z (coordField4 v₀ z)
          (coordField4 a z) (coordField4 b z) (coordField4 c z) (coordField4 d z) =
        -covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
          (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) z (coordField4 v₀ z)
          (coordField4 b z) (coordField4 a z) (coordField4 c z) (coordField4 d z) := by
    intro a b c d
    simp_rw [covDeriv04_prm_conformal_formula w hw_smooth hw_indep_r p hp z v₀]
    rw [prmNablaREntry_antisymm_first]; ring
  have hs2 : ∀ a b c d : Fin 4,
      covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
          (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) z (coordField4 v₀ z)
          (coordField4 a z) (coordField4 b z) (coordField4 c z) (coordField4 d z) =
        -covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
          (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) z (coordField4 v₀ z)
          (coordField4 a z) (coordField4 b z) (coordField4 d z) (coordField4 c z) := by
    intro a b c d
    simp_rw [covDeriv04_prm_conformal_formula w hw_smooth hw_indep_r p hp z v₀]
    rw [prmNablaREntry_antisymm_last]; ring
  have hs3 : ∀ a b c d : Fin 4,
      covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
          (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) z (coordField4 v₀ z)
          (coordField4 a z) (coordField4 b z) (coordField4 c z) (coordField4 d z) =
        covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
          (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) z (coordField4 v₀ z)
          (coordField4 c z) (coordField4 d z) (coordField4 a z) (coordField4 b z) := by
    intro a b c d
    simp_rw [covDeriv04_prm_conformal_formula w hw_smooth hw_indep_r p hp z v₀]
    rw [prmNablaREntry_swap_pairs]
    have hg : ∀ p₁ p₂, prmMetricEntry w p z.1 p₁ p₂ = prmMetricEntry w p z.1 p₂ p₁ :=
      fun p₁ p₂ ↦ by fin_cases p₁ <;> fin_cases p₂ <;> simp [prmMetricEntry_def]
    have hS : ∀ p₁ p₂, prmNablaSEntry w p v₀ z.1 p₁ p₂ = prmNablaSEntry w p v₀ z.1 p₂ p₁ :=
      fun p₁ p₂ ↦ by fin_cases v₀ <;> fin_cases p₁ <;> fin_cases p₂ <;> rfl
    rw [hg a d, hS b c, hg b c, hS a d, hg a c, hS b d, hg b d, hS a c]; ring
  refine covDeriv04_gprm_symm_reduction hs1 hs2 hs3
    (prmNablaCEntry_antisymm_first w p v₀ z.1) (prmNablaCEntry_antisymm_last w p v₀ z.1)
    (prmNablaCEntry_swap_pairs w p v₀ z.1) ?_ i j l m
  intro a b c d hab hcd hord
  rw [covDeriv04_prm_conformal_formula, prmNablaCEntry_of_ord w p v₀ z.1 hab hcd hord]
  by_cases ha0 : a = 0
  · subst ha0
    rw [prmNablaREntry_of_ord w p v₀ z.1 hab hcd hord]
    have hord' : 0 < c ∨ b ≤ d := by
      rcases hord with h | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
    exact covDeriv04_prm_conformal_a0 w p hp z v₀ hab hcd hord'
  · have hb0 : b ≠ 0 := fun h ↦ Fin.not_lt_zero _ (h ▸ hab)
    have hc0 : c ≠ 0 := by
      intro h; subst h
      rcases hord with h1 | ⟨rfl, _⟩
      · exact Fin.not_lt_zero _ h1
      · exact ha0 rfl
    have hd0 : d ≠ 0 := fun h ↦ Fin.not_lt_zero _ (h ▸ hcd)
    rw [prmNablaREntry_zero_of_all_ne_zero w p v₀ z.1 ha0 hb0 hc0 hd0 hab hcd hord,
      prmNablaSEntry_zero_of_ne_zero w p v₀ z.1 hb0 hc0,
      prmNablaSEntry_zero_of_ne_zero w p v₀ z.1 ha0 hd0,
      prmNablaSEntry_zero_of_ne_zero w p v₀ z.1 hb0 hd0,
      prmNablaSEntry_zero_of_ne_zero w p v₀ z.1 ha0 hc0]
    simp [prmNablaCOrdered, ha0]

/-- Explicit `∇P` component table `P_{ijlm, v₀}` for the pure radiation metric `\eqref{prm}`. -/
def prmNablaPEntry (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) : ℝ :=
  prmNablaREntry w p v₀ z i j l m -
    (1 / 3 : ℝ) * (prmMetricEntry w p z i m * prmNablaSEntry w p v₀ z j l -
      prmMetricEntry w p z j m * prmNablaSEntry w p v₀ z i l)

theorem prmNablaPEntry_def (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) :
    prmNablaPEntry w p v₀ z i j l m =
      prmNablaREntry w p v₀ z i j l m -
        (1 / 3 : ℝ) * (prmMetricEntry w p z i m * prmNablaSEntry w p v₀ z j l -
          prmMetricEntry w p z j m * prmNablaSEntry w p v₀ z i l) := by rfl

/-- Complete `∇P` covariant derivative formula for the pure radiation metric `\eqref{prm}`. -/
theorem covDeriv04_prm_projective_eq (z : halfSpace4) (v₀ i j l m : Fin 4) :
    covDeriv04 (prmMetric w hw_smooth hw_indep_r p hp)
        (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) z (coordField4 v₀ z)
        (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) =
      prmNablaPEntry w p v₀ z.1 i j l m := by
  have hdim : (Module.finrank ℝ Coord4 : ℝ) = 4 := by exact_mod_cast finrank_coord4
  have hD : ∀ (y : halfSpace4) (a b c d : TangentSpace 𝓘(ℝ, Coord4) y),
      projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) y a b c d =
        riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) y a b c d -
          ((1 / 3 : ℝ) * (prmMetric w hw_smooth hw_indep_r p hp y a d *
              ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) y b c) +
            0 * (prmMetric w hw_smooth hw_indep_r p hp y b c *
              ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) y a d) +
            0 * (prmMetric w hw_smooth hw_indep_r p hp y a c *
              ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) y b d) +
            (-(1 / 3 : ℝ)) * (prmMetric w hw_smooth hw_indep_r p hp y b d *
              ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) y a c)) := by
    intro y a b c d
    simp only [projectiveCurvature04_apply, hdim]
    ring
  rw [covDeriv04_of_R_sub_gS (prmMetric w hw_smooth hw_indep_r p hp)
      (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) (1 / 3) 0 0 (-(1 / 3))
      hD (prmRiemannEntry w) (prmRicciEntry w p)
      (riemannTensor04_prmMetric_eq w hw_smooth hw_indep_r p hp)
      (differentiableAt_prmRiemannEntry w hw_smooth hw_indep_r z.2)
      (ricciTensor02_prmMetric_eq w hw_smooth hw_indep_r p hp)
      (differentiableAt_prmRicciEntry w hw_smooth hw_indep_r p z.2),
    covDeriv04_prm_riemann_eq]
  simp_rw [prmMetric_coordField4, covDeriv02_prm_ricci_eq]
  rw [prmNablaPEntry_def]
  ring

/-- Explicit `∇T` component table `T_{ij, v₀}` for `\eqref{prm}` (`main.tex` L298–299). -/
def prmNablaTEntry (c G_grav : ℝ) (v₀ : Fin 4) (z : Coord4) (i j : Fin 4) : ℝ :=
  (c ^ 4 / (8 * Real.pi * G_grav)) * prmNablaSEntry w p v₀ z i j

theorem prmNablaTEntry_def (c G_grav : ℝ) (v₀ : Fin 4) (z : Coord4) (i j : Fin 4) :
    prmNablaTEntry w p c G_grav v₀ z i j =
      (c ^ 4 / (8 * Real.pi * G_grav)) * prmNablaSEntry w p v₀ z i j := by rfl

/-- Complete `∇T` covariant derivative table for `\eqref{prm}` (`main.tex` lines 298–299). -/
theorem covDeriv02_prm_energyMomentum_eq (c G_grav : ℝ) (z : halfSpace4) (v₀ i j : Fin 4) :
    covDeriv02 (prmMetric w hw_smooth hw_indep_r p hp)
        (energyMomentumTensor (prmMetric w hw_smooth hw_indep_r p hp) c G_grav) z
        (coordField4 v₀ z) (coordField4 i z) (coordField4 j z) =
      prmNablaTEntry w p c G_grav v₀ z.1 i j := by
  rw [covDeriv02_energyMomentumTensor_of_scalarCurv_zero _ c G_grav
      (scalarCurv_prmMetric_eq_zero w hw_smooth hw_indep_r p hp) (prmRicciEntry w p)
      (ricciTensor02_prmMetric_eq w hw_smooth hw_indep_r p hp)
      (differentiableAt_prmRicciEntry w hw_smooth hw_indep_r p z.2),
    covDeriv02_prm_ricci_eq, prmNablaTEntry_def]

/-- Cyclic sums `\eqref{cst}` of `∇T` for `\eqref{prm}` (`main.tex` lines 387–389). -/
theorem prm_energyMomentum_cyclic_sum (c G_grav : ℝ) (z : halfSpace4) (v₀ i j : Fin 4) :
    let g := prmMetric w hw_smooth hw_indep_r p hp
    let T := energyMomentumTensor g c G_grav
    covDeriv02 g T z (coordField4 v₀ z) (coordField4 i z) (coordField4 j z) +
      covDeriv02 g T z (coordField4 i z) (coordField4 j z) (coordField4 v₀ z) +
      covDeriv02 g T z (coordField4 j z) (coordField4 v₀ z) (coordField4 i z) =
    prmNablaTEntry w p c G_grav v₀ z.1 i j + prmNablaTEntry w p c G_grav i z.1 j v₀ +
      prmNablaTEntry w p c G_grav j z.1 v₀ i := by
  simp_rw [covDeriv02_prm_energyMomentum_eq]

/-- Codazzi differences `\eqref{codt}` of `∇T` for `\eqref{prm}` (`main.tex` lines 394–395). -/
theorem prm_energyMomentum_codazzi_diff (c G_grav : ℝ) (z : halfSpace4) :
    let g := prmMetric w hw_smooth hw_indep_r p hp
    let T := energyMomentumTensor g c G_grav
    (covDeriv02 g T z (coordField4 0 z) (coordField4 0 z) (coordField4 2 z) -
        covDeriv02 g T z (coordField4 2 z) (coordField4 0 z) (coordField4 0 z) =
      c ^ 4 * p ^ 2 * (pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1) * z.1 2 /
        (16 * Real.pi * G_grav)) ∧
    (covDeriv02 g T z (coordField4 0 z) (coordField4 0 z) (coordField4 3 z) -
        covDeriv02 g T z (coordField4 3 z) (coordField4 0 z) (coordField4 0 z) =
      c ^ 4 * p ^ 2 * (pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1) * z.1 2 /
        (16 * Real.pi * G_grav)) := by
  simp_rw [covDeriv02_prm_energyMomentum_eq, prmNablaTEntry_def, prmNablaSEntry_def]
  constructor <;> ring

end PrmCovDerivTables

end Papers.arxiv_1703_10734
