module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. Hristova, "Monotone-iterative technique for an initial value problem for difference equations
with non--instantaneous impulses", arXiv:1702.02770v1 (2017-02-09),
https://arxiv.org/abs/1702.02770. Original paper copyright (c) 2017 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_1702_02770.Linear

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monotone Iteration Operator for Nonlinear Non-Instantaneous Impulsive Difference Equations

Linearized iteration equation, closed-form operator `Q`, order-interval invariance, and lower/upper
solution preservation for nonlinear difference equations with non-instantaneous impulses, formalized
under standard Lean axioms from Section 4 of S. Hristova, *Monotone-iterative technique for an
initial value problem for difference equations with non--instantaneous impulses*
(`arXiv:1702.02770v1`, dated 2017-02-09).

## Main declarations

* `Papers.arxiv_1702_02770.activeBlockIdx`, `Papers.arxiv_1702_02770.activeBlockIdx_eq`,
  `Papers.arxiv_1702_02770.activeBlockIdx_eq_zero_of_notMem`: canonical unique impulse block index
  on `unionJ p n d`.
* `Papers.arxiv_1702_02770.psiFun`, `Papers.arxiv_1702_02770.upsilonFun`,
  `Papers.arxiv_1702_02770.xiFun`, `Papers.arxiv_1702_02770.IsIterLinearSol`,
  `Papers.arxiv_1702_02770.iterOp`: shifted nonlinearities, linearized iteration equation, and the
  closed-form monotone iteration operator `Q`.
* `Papers.arxiv_1702_02770.isIterLinearSol_iterOp`,
  `Papers.arxiv_1702_02770.eqOn_iterOp_of_isIterLinearSol`,
  `Papers.arxiv_1702_02770.existsUniqueOn_isIterLinearSol`,
  `Papers.arxiv_1702_02770.iterOp_congr`, `Papers.arxiv_1702_02770.isSol_iff_iterOp_eqOn`:
  well-definedness, uniqueness on `domainGrid n p`, and fixed-point characterization of solutions.
* `Papers.arxiv_1702_02770.le_iterOp_of_isLowerSol`,
  `Papers.arxiv_1702_02770.iterOp_le_of_isUpperSol`,
  `Papers.arxiv_1702_02770.iterOp_monoOn_solInterval`,
  `Papers.arxiv_1702_02770.iterOp_mem_solInterval`, `Papers.arxiv_1702_02770.isLowerSol_iterOp`,
  `Papers.arxiv_1702_02770.isUpperSol_iterOp`: properties (P1), (P2), order-interval invariance,
  and preservation of lower and upper solutions.

## Source correspondence

* `main.tex` (`arXiv:1702.02770v1`), Section 4 (lines 300–427): linearized iteration IVP
  Eqs. (9)–(10), operator `Q : S(α, β) → S(α, β)`, properties (P1) and (P2), and preservation of
  lower and upper solutions Eqs. (11)–(13).

## Formalization notes

None for the iteration operator and properties (P1)–(P2) (using the repaired terminal-step range
set `Papers.arxiv_1702_02770.omegaTwo`; see `Defs.lean`).
-/

public section

namespace Papers.arxiv_1702_02770

/-! ### Active impulse block index and shifted nonlinearities -/

/-- Canonical impulse block index `k ∈ Finset.Icc 1 p` such that `m ∈ intervalJ p n d k`,
defaulting to `0` off `unionJ p n d`. -/
@[expose] def activeBlockIdx (p : ℕ) (n d : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 p, if m ∈ intervalJ p n d k then k else 0

theorem activeBlockIdx_def (p : ℕ) (n d : ℕ → ℕ) (m : ℕ) :
    activeBlockIdx p n d m =
      ∑ k ∈ Finset.Icc 1 p, if m ∈ intervalJ p n d k then k else 0 :=
  rfl

/-- For `m ∈ intervalJ p n d k` (`k ∈ Finset.Icc 1 p`) under `IsImpulsePartition p n d`,
`activeBlockIdx p n d m = k`. -/
theorem activeBlockIdx_eq {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    {k m : ℕ} (hk : k ∈ Finset.Icc 1 p) (hm : m ∈ intervalJ p n d k) :
    activeBlockIdx p n d m = k := by
  rw [activeBlockIdx_def, Finset.sum_eq_single k]
  · simp [hm]
  · intro j _ hjne
    have hnot : m ∉ intervalJ p n d j := fun hmj ↦ hjne (eq_of_mem_intervalJ h hmj hm)
    simp [hnot]
  · intro hnot
    exact absurd hk hnot

/-- Outside `unionJ p n d`, `activeBlockIdx p n d m` evaluates to `0`. -/
theorem activeBlockIdx_eq_zero_of_notMem {p : ℕ} {n d : ℕ → ℕ} {m : ℕ}
    (hm : m ∉ unionJ p n d) : activeBlockIdx p n d m = 0 := by
  rw [activeBlockIdx_def]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hnot : m ∉ intervalJ p n d k := fun hmk ↦ hm (mem_unionJ_iff.mpr ⟨k, hk, hmk⟩)
  simp [hnot]

/-- Shifted step nonlinearity `ψ(m, x, y) = f m x y - P m * x - K m * y`. -/
@[expose] def psiFun (f : ℕ → ℝ → ℝ → ℝ) (P K : ℕ → ℝ) (m : ℕ) (x y : ℝ) : ℝ :=
  f m x y - P m * x - K m * y

theorem psiFun_def (f : ℕ → ℝ → ℝ → ℝ) (P K : ℕ → ℝ) (m : ℕ) (x y : ℝ) :
    psiFun f P K m x y = f m x y - P m * x - K m * y :=
  rfl

/-- Shifted impulse nonlinearity `υ(k, z) = F k z - T k * z`. -/
@[expose] def upsilonFun (F : ℕ → ℝ → ℝ) (T : ℕ → ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  F k z - T k * z

theorem upsilonFun_def (F : ℕ → ℝ → ℝ) (T : ℕ → ℝ) (k : ℕ) (z : ℝ) :
    upsilonFun F T k z = F k z - T k * z :=
  rfl

/-- Shifted active-impulse nonlinearity `ξ(m, y, w) = g m y w - M m * y - L m * w`. -/
@[expose] def xiFun (g : ℕ → ℝ → ℝ → ℝ) (M L : ℕ → ℝ) (m : ℕ) (y w : ℝ) : ℝ :=
  g m y w - M m * y - L m * w

theorem xiFun_def (g : ℕ → ℝ → ℝ → ℝ) (M L : ℕ → ℝ) (m : ℕ) (y w : ℝ) :
    xiFun g M L m y w = g m y w - M m * y - L m * w :=
  rfl

/-! ### Linearized iteration equation and operator `Q` -/

/-- Solution predicate for the linearized non-instantaneous impulsive initial value problem
associated with `(f, F, g, x₀, P, K, T, M, L)` at reference function `η : ℕ → ℝ`. -/
@[expose] def IsIterLinearSol (p : ℕ) (n d : ℕ → ℕ)
    (f : ℕ → ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ) (g : ℕ → ℝ → ℝ → ℝ) (x₀ : ℝ)
    (P K T M L η u : ℕ → ℝ) : Prop :=
  (∀ m ∈ unionI p n d,
    u (m + 1) = P m * u m + K m * u (m + 1) + psiFun f P K m (η m) (η (m + 1))) ∧
  (∀ k ∈ Finset.Icc 1 p, u (n k) = T k * u (n k - 1) + upsilonFun F T k (η (n k - 1))) ∧
  (∀ k ∈ Finset.Icc 1 p, ∀ m ∈ intervalJ p n d k,
    u m = M m * u m + L m * u (n k) + xiFun g M L m (η m) (η (n k))) ∧
  u (n 0) = x₀

theorem isIterLinearSol_def (p : ℕ) (n d : ℕ → ℕ)
    (f : ℕ → ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ) (g : ℕ → ℝ → ℝ → ℝ) (x₀ : ℝ)
    (P K T M L η u : ℕ → ℝ) :
    IsIterLinearSol p n d f F g x₀ P K T M L η u =
      ((∀ m ∈ unionI p n d,
        u (m + 1) = P m * u m + K m * u (m + 1) + psiFun f P K m (η m) (η (m + 1))) ∧
      (∀ k ∈ Finset.Icc 1 p, u (n k) = T k * u (n k - 1) + upsilonFun F T k (η (n k - 1))) ∧
      (∀ k ∈ Finset.Icc 1 p, ∀ m ∈ intervalJ p n d k,
        u m = M m * u m + L m * u (n k) + xiFun g M L m (η m) (η (n k))) ∧
      u (n 0) = x₀) :=
  rfl

theorem isIterLinearSol_iff {p : ℕ} {n d : ℕ → ℕ}
    {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ}
    {P K T M L η u : ℕ → ℝ} :
    IsIterLinearSol p n d f F g x₀ P K T M L η u ↔
      (∀ m ∈ unionI p n d,
        u (m + 1) = P m * u m + K m * u (m + 1) + psiFun f P K m (η m) (η (m + 1))) ∧
      (∀ k ∈ Finset.Icc 1 p, u (n k) = T k * u (n k - 1) + upsilonFun F T k (η (n k - 1))) ∧
      (∀ k ∈ Finset.Icc 1 p, ∀ m ∈ intervalJ p n d k,
        u m = M m * u m + L m * u (n k) + xiFun g M L m (η m) (η (n k))) ∧
      u (n 0) = x₀ :=
  Iff.rfl

/-- Step-equation component of `IsIterLinearSol`. -/
theorem IsIterLinearSol.step_eq {p : ℕ} {n d : ℕ → ℕ}
    {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ}
    {P K T M L η u : ℕ → ℝ} (hu : IsIterLinearSol p n d f F g x₀ P K T M L η u)
    {m : ℕ} (hm : m ∈ unionI p n d) :
    u (m + 1) = P m * u m + K m * u (m + 1) + psiFun f P K m (η m) (η (m + 1)) :=
  hu.1 m hm

/-- Impulse-point equation component of `IsIterLinearSol`. -/
theorem IsIterLinearSol.impulse_eq {p : ℕ} {n d : ℕ → ℕ}
    {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ}
    {P K T M L η u : ℕ → ℝ} (hu : IsIterLinearSol p n d f F g x₀ P K T M L η u)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 p) :
    u (n k) = T k * u (n k - 1) + upsilonFun F T k (η (n k - 1)) :=
  hu.2.1 k hk

/-- Active-impulse equation component of `IsIterLinearSol`. -/
theorem IsIterLinearSol.active_eq {p : ℕ} {n d : ℕ → ℕ}
    {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ}
    {P K T M L η u : ℕ → ℝ} (hu : IsIterLinearSol p n d f F g x₀ P K T M L η u)
    {k m : ℕ} (hk : k ∈ Finset.Icc 1 p) (hm : m ∈ intervalJ p n d k) :
    u m = M m * u m + L m * u (n k) + xiFun g M L m (η m) (η (n k)) :=
  hu.2.2.1 k hk m hm

/-- Initial-condition component of `IsIterLinearSol`. -/
theorem IsIterLinearSol.init_eq {p : ℕ} {n d : ℕ → ℕ}
    {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ}
    {P K T M L η u : ℕ → ℝ} (hu : IsIterLinearSol p n d f F g x₀ P K T M L η u) :
    u (n 0) = x₀ :=
  hu.2.2.2

/-- Solutions of `IsIterLinearSol` depend only on values on `domainGrid n p` in both `u` and `η`. -/
theorem IsIterLinearSol.congr {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ}
    {P K T M L η₁ η₂ u₁ u₂ : ℕ → ℝ}
    (hu : IsIterLinearSol p n d f F g x₀ P K T M L η₁ u₁)
    (hη : ∀ m ∈ domainGrid n p, η₁ m = η₂ m)
    (heq : ∀ m ∈ domainGrid n p, u₁ m = u₂ m) :
    IsIterLinearSol p n d f F g x₀ P K T M L η₂ u₂ := by
  refine ⟨fun m hm ↦ ?_, fun k hk ↦ ?_, fun k hk m hm ↦ ?_, ?_⟩
  · rw [← heq m (mem_domainGrid_of_mem_unionI h hm),
      ← heq (m + 1) (succ_mem_domainGrid_of_mem_unionI h hm),
      ← hη m (mem_domainGrid_of_mem_unionI h hm),
      ← hη (m + 1) (succ_mem_domainGrid_of_mem_unionI h hm)]
    exact hu.step_eq hm
  · rw [← heq (n k) (n_mem_domainGrid_of_mem_Icc h hk),
      ← heq (n k - 1) (pred_n_mem_domainGrid_of_mem_Icc h hk),
      ← hη (n k - 1) (pred_n_mem_domainGrid_of_mem_Icc h hk)]
    exact hu.impulse_eq hk
  · rw [← heq m (mem_domainGrid_of_mem_intervalJ h hm),
      ← heq (n k) (n_mem_domainGrid_of_mem_Icc h hk),
      ← hη m (mem_domainGrid_of_mem_intervalJ h hm),
      ← hη (n k) (n_mem_domainGrid_of_mem_Icc h hk)]
    exact hu.active_eq hk hm
  · rw [← heq (n 0) (n_zero_mem_domainGrid h)]
    exact hu.init_eq

/-- Equivalence between `IsIterLinearSol` and `IsLinearSol` when `K m ≠ 1` on `unionI p n d`. -/
theorem isIterLinearSol_iff_isLinearSol {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ}
    {P K T M L η u : ℕ → ℝ} (hK : ∀ m ∈ unionI p n d, K m ≠ 1) :
    IsIterLinearSol p n d f F g x₀ P K T M L η u ↔
      IsLinearSol p n d
        (fun m ↦ P m / (1 - K m))
        (fun m ↦ psiFun f P K m (η m) (η (m + 1)) / (1 - K m))
        T
        (fun k ↦ upsilonFun F T k (η (n k - 1)))
        M L
        (fun m ↦ xiFun g M L m (η m) (η (n (activeBlockIdx p n d m))))
        x₀ u := by
  rw [isIterLinearSol_iff, isLinearSol_iff]
  refine and_congr ?_ (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
  · refine forall₂_congr fun m hm ↦ ?_
    have h1K : 1 - K m ≠ 0 := sub_ne_zero.mpr (hK m hm).symm
    constructor
    · intro hstep
      have hmul : (1 - K m) * u (m + 1) = P m * u m + psiFun f P K m (η m) (η (m + 1)) := by
        linarith
      calc
        u (m + 1) = (1 - K m) * u (m + 1) / (1 - K m) := (mul_div_cancel_left₀ _ h1K).symm
        _ = (P m * u m + psiFun f P K m (η m) (η (m + 1))) / (1 - K m) := by rw [hmul]
        _ = P m / (1 - K m) * u m + psiFun f P K m (η m) (η (m + 1)) / (1 - K m) := by ring
    · intro hlin
      have hmul : (1 - K m) * u (m + 1) = P m * u m + psiFun f P K m (η m) (η (m + 1)) := by
        calc
          (1 - K m) * u (m + 1)
            = (1 - K m) * (P m / (1 - K m) * u m +
                psiFun f P K m (η m) (η (m + 1)) / (1 - K m)) := by rw [hlin]
          _ = P m * ((1 - K m) / (1 - K m)) * u m +
                psiFun f P K m (η m) (η (m + 1)) * ((1 - K m) / (1 - K m)) := by ring
          _ = P m * u m + psiFun f P K m (η m) (η (m + 1)) := by rw [div_self h1K]; ring
      linarith
  · refine forall₂_congr fun k hk ↦ forall₂_congr fun m hm ↦ ?_
    rw [activeBlockIdx_eq h hk hm]

/-- Equivalence between `IsSol` and self-consistency `IsIterLinearSol ... u u`. -/
theorem isSol_iff_isIterLinearSol_self {p : ℕ} {n d : ℕ → ℕ}
    {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ}
    (P K T M L : ℕ → ℝ) {u : ℕ → ℝ} :
    IsSol p n d f F g x₀ u ↔ IsIterLinearSol p n d f F g x₀ P K T M L u u := by
  rw [isSol_iff, isIterLinearSol_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl))
  · refine forall₂_congr fun m _ ↦ ?_
    rw [psiFun_def]
    constructor <;> intro h <;> linarith
  · refine forall₂_congr fun k _ ↦ ?_
    rw [upsilonFun_def]
    constructor <;> intro h <;> linarith
  · refine forall₂_congr fun k _ ↦ forall₂_congr fun m _ ↦ ?_
    rw [xiFun_def]
    constructor <;> intro h <;> linarith

/-- Closed-form monotone iteration operator `Q` mapping `η : ℕ → ℝ` to the unique solution of the
linearized non-instantaneous impulsive initial value problem `IsIterLinearSol ... η`. -/
@[expose] noncomputable def iterOp (p : ℕ) (n d : ℕ → ℕ)
    (f : ℕ → ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ) (g : ℕ → ℝ → ℝ → ℝ) (x₀ : ℝ)
    (P K T M L η : ℕ → ℝ) : ℕ → ℝ :=
  linearSolFormula p n d
    (fun m ↦ P m / (1 - K m))
    (fun m ↦ psiFun f P K m (η m) (η (m + 1)) / (1 - K m))
    T
    (fun k ↦ upsilonFun F T k (η (n k - 1)))
    M L
    (fun m ↦ xiFun g M L m (η m) (η (n (activeBlockIdx p n d m))))
    x₀

theorem iterOp_def (p : ℕ) (n d : ℕ → ℕ)
    (f : ℕ → ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ) (g : ℕ → ℝ → ℝ → ℝ) (x₀ : ℝ)
    (P K T M L η : ℕ → ℝ) :
    iterOp p n d f F g x₀ P K T M L η =
      linearSolFormula p n d
        (fun m ↦ P m / (1 - K m))
        (fun m ↦ psiFun f P K m (η m) (η (m + 1)) / (1 - K m))
        T
        (fun k ↦ upsilonFun F T k (η (n k - 1)))
        M L
        (fun m ↦ xiFun g M L m (η m) (η (n (activeBlockIdx p n d m))))
        x₀ :=
  rfl

/-- `iterOp ... η` solves the linearized iteration equation whenever `K m ≠ 1` on `unionI p n d`
and `M m ≠ 1` on `unionJ p n d`. -/
theorem isIterLinearSol_iterOp {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    (f : ℕ → ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ) (g : ℕ → ℝ → ℝ → ℝ) (x₀ : ℝ)
    (P K T M L : ℕ → ℝ) (hK : ∀ m ∈ unionI p n d, K m ≠ 1)
    (hM : ∀ m ∈ unionJ p n d, M m ≠ 1) (η : ℕ → ℝ) :
    IsIterLinearSol p n d f F g x₀ P K T M L η (iterOp p n d f F g x₀ P K T M L η) := by
  rw [isIterLinearSol_iff_isLinearSol h hK, iterOp_def]
  exact isLinearSol_linearSolFormula h hM

/-- Any solution `u` of `IsIterLinearSol ... η` agrees on `domainGrid n p` with `iterOp ... η`. -/
theorem eqOn_iterOp_of_isIterLinearSol {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ}
    {P K T M L η u : ℕ → ℝ} (hK : ∀ m ∈ unionI p n d, K m ≠ 1)
    (hM : ∀ m ∈ unionJ p n d, M m ≠ 1)
    (hu : IsIterLinearSol p n d f F g x₀ P K T M L η u) :
    ∀ m ∈ domainGrid n p, u m = iterOp p n d f F g x₀ P K T M L η m := by
  rw [isIterLinearSol_iff_isLinearSol h hK] at hu
  exact eqOn_linearSolFormula_of_isLinearSol h hM hu

/-- Existence and uniqueness on `domainGrid n p` for the linearized iteration equation. -/
theorem existsUniqueOn_isIterLinearSol {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    (f : ℕ → ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ) (g : ℕ → ℝ → ℝ → ℝ) (x₀ : ℝ)
    (P K T M L : ℕ → ℝ) (hK : ∀ m ∈ unionI p n d, K m ≠ 1)
    (hM : ∀ m ∈ unionJ p n d, M m ≠ 1) (η : ℕ → ℝ) :
    ∃ u, IsIterLinearSol p n d f F g x₀ P K T M L η u ∧
      (∀ v, IsIterLinearSol p n d f F g x₀ P K T M L η v → ∀ m ∈ domainGrid n p, v m = u m) ∧
      (∀ m ∈ domainGrid n p, u m = iterOp p n d f F g x₀ P K T M L η m) :=
  ⟨iterOp p n d f F g x₀ P K T M L η,
    isIterLinearSol_iterOp h f F g x₀ P K T M L hK hM η,
    fun _ hv ↦ eqOn_iterOp_of_isIterLinearSol h hK hM hv,
    fun _ _ ↦ rfl⟩

/-- `iterOp` depends on `η` only through its values on `domainGrid n p`. -/
theorem iterOp_congr {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ}
    {P K T M L η₁ η₂ : ℕ → ℝ} (hK : ∀ m ∈ unionI p n d, K m ≠ 1)
    (hM : ∀ m ∈ unionJ p n d, M m ≠ 1)
    (heq : ∀ m ∈ domainGrid n p, η₁ m = η₂ m) :
    ∀ m ∈ domainGrid n p,
      iterOp p n d f F g x₀ P K T M L η₁ m = iterOp p n d f F g x₀ P K T M L η₂ m := by
  have hsol : IsIterLinearSol p n d f F g x₀ P K T M L η₂
      (iterOp p n d f F g x₀ P K T M L η₁) :=
    (isIterLinearSol_iterOp h f F g x₀ P K T M L hK hM η₁).congr h heq (fun _ _ ↦ rfl)
  exact eqOn_iterOp_of_isIterLinearSol h hK hM hsol

/-- A discrete function `u` solves the nonlinear NIDE iff `iterOp ... u` agrees with `u` on
`domainGrid n p`. -/
theorem isSol_iff_iterOp_eqOn {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ}
    (P K T M L : ℕ → ℝ) {u : ℕ → ℝ} (hK : ∀ m ∈ unionI p n d, K m ≠ 1)
    (hM : ∀ m ∈ unionJ p n d, M m ≠ 1) :
    IsSol p n d f F g x₀ u ↔
      ∀ m ∈ domainGrid n p, iterOp p n d f F g x₀ P K T M L u m = u m := by
  constructor
  · intro hu m hm
    exact (eqOn_iterOp_of_isIterLinearSol h hK hM
      ((isSol_iff_isIterLinearSol_self P K T M L).mp hu) m hm).symm
  · intro hfix
    rw [isSol_iff_isIterLinearSol_self P K T M L]
    exact (isIterLinearSol_iterOp h f F g x₀ P K T M L hK hM u).congr h (fun _ _ ↦ rfl) hfix

/-! ### Properties (P1), (P2), and lower/upper solution preservation -/

private lemma step_ineq_div_of_mul_le {P K a b : ℝ} (hK : K < 1)
    (hbound : b ≤ P * a + K * b) : b ≤ P / (1 - K) * a := by
  have h1K : 0 < 1 - K := sub_pos.mpr hK
  have hmul : (1 - K) * b ≤ P * a := by linarith
  calc
    b = (1 - K) * b / (1 - K) := (mul_div_cancel_left₀ b h1K.ne').symm
    _ ≤ P * a / (1 - K) := div_le_div_of_nonneg_right hmul h1K.le
    _ = P / (1 - K) * a := by ring

/-- Property (P1), lower half: any lower solution `η` satisfies `η ≤ iterOp ... η` on
`domainGrid n p`. -/
theorem le_iterOp_of_isLowerSol {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ}
    {P K T M L η : ℕ → ℝ}
    (hP : ∀ m ∈ unionI p n d, 0 < P m)
    (hK : ∀ m ∈ unionI p n d, K m < 1)
    (hT : ∀ k ∈ Finset.Icc 1 p, 0 < T k)
    (hM : ∀ m ∈ unionJ p n d, M m < 1)
    (hL : ∀ m ∈ unionJ p n d, 0 < L m)
    (hη : IsLowerSol p n d f F g x₀ η) :
    ∀ m ∈ domainGrid n p, η m ≤ iterOp p n d f F g x₀ P K T M L η m := by
  have hK_ne : ∀ m ∈ unionI p n d, K m ≠ 1 := fun m hm ↦ (hK m hm).ne
  have hM_ne : ∀ m ∈ unionJ p n d, M m ≠ 1 := fun m hm ↦ (hM m hm).ne
  have hu := isIterLinearSol_iterOp h f F g x₀ P K T M L hK_ne hM_ne η
  let w : ℕ → ℝ := fun m ↦ η m - iterOp p n d f F g x₀ P K T M L η m
  have hw : ∀ m ∈ domainGrid n p, w m ≤ 0 := by
    refine nonpos_of_linear_ineq h
      (fun m hm ↦ div_pos (hP m hm) (sub_pos.mpr (hK m hm)))
      hT hM hL ?_ ?_ ?_ ?_
    · intro m hm
      have h1 := hη.1 m hm
      have h2 := hu.step_eq hm
      rw [psiFun_def] at h2
      exact step_ineq_div_of_mul_le (hK m hm) (by dsimp [w]; linarith)
    · intro k hk
      have h1 := hη.2.1 k hk
      have h2 := hu.impulse_eq hk
      rw [upsilonFun_def] at h2
      dsimp [w]; linarith
    · intro k hk m hm
      have h1 := hη.2.2.1 k hk m hm
      have h2 := hu.active_eq hk hm
      rw [xiFun_def] at h2
      dsimp [w]; linarith
    · have h1 := hη.2.2.2
      have h2 := hu.init_eq
      dsimp [w]; linarith
  intro m hm
  linarith [hw m hm]

/-- Property (P1), upper half: any upper solution `η` satisfies `iterOp ... η ≤ η` on
`domainGrid n p`. -/
theorem iterOp_le_of_isUpperSol {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ}
    {P K T M L η : ℕ → ℝ}
    (hP : ∀ m ∈ unionI p n d, 0 < P m)
    (hK : ∀ m ∈ unionI p n d, K m < 1)
    (hT : ∀ k ∈ Finset.Icc 1 p, 0 < T k)
    (hM : ∀ m ∈ unionJ p n d, M m < 1)
    (hL : ∀ m ∈ unionJ p n d, 0 < L m)
    (hη : IsUpperSol p n d f F g x₀ η) :
    ∀ m ∈ domainGrid n p, iterOp p n d f F g x₀ P K T M L η m ≤ η m := by
  have hK_ne : ∀ m ∈ unionI p n d, K m ≠ 1 := fun m hm ↦ (hK m hm).ne
  have hM_ne : ∀ m ∈ unionJ p n d, M m ≠ 1 := fun m hm ↦ (hM m hm).ne
  have hu := isIterLinearSol_iterOp h f F g x₀ P K T M L hK_ne hM_ne η
  let w : ℕ → ℝ := fun m ↦ iterOp p n d f F g x₀ P K T M L η m - η m
  have hw : ∀ m ∈ domainGrid n p, w m ≤ 0 := by
    refine nonpos_of_linear_ineq h
      (fun m hm ↦ div_pos (hP m hm) (sub_pos.mpr (hK m hm)))
      hT hM hL ?_ ?_ ?_ ?_
    · intro m hm
      have h1 := hη.1 m hm
      have h2 := hu.step_eq hm
      rw [psiFun_def] at h2
      exact step_ineq_div_of_mul_le (hK m hm) (by dsimp [w]; linarith)
    · intro k hk
      have h1 := hη.2.1 k hk
      have h2 := hu.impulse_eq hk
      rw [upsilonFun_def] at h2
      dsimp [w]; linarith
    · intro k hk m hm
      have h1 := hη.2.2.1 k hk m hm
      have h2 := hu.active_eq hk hm
      rw [xiFun_def] at h2
      dsimp [w]; linarith
    · have h1 := hη.2.2.2
      have h2 := hu.init_eq
      dsimp [w]; linarith
  intro m hm
  linarith [hw m hm]

/-- Property (P2): the operator `iterOp` is monotone on `solInterval p n α β` under the
one-sided Lipschitz conditions on `f`, `F`, and `g`. -/
theorem iterOp_monoOn_solInterval {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} (x₀ : ℝ)
    {P K T M L α β : ℕ → ℝ}
    (hP : ∀ m ∈ unionI p n d, 0 < P m)
    (hK : ∀ m ∈ unionI p n d, K m < 1)
    (hf_lip : ∀ m ∈ unionI p n d,
      ∀ x₁ ∈ omegaOne p n d α β, ∀ x₂ ∈ omegaOne p n d α β, x₁ ≤ x₂ →
      ∀ x₃ ∈ omegaTwo p n d α β, ∀ x₄ ∈ omegaTwo p n d α β, x₃ ≤ x₄ →
      f m x₁ x₃ - f m x₂ x₄ ≤ P m * (x₁ - x₂) + K m * (x₃ - x₄))
    (hT : ∀ k ∈ Finset.Icc 1 p, 0 < T k)
    (hF_lip : ∀ k ∈ Finset.Icc 1 p,
      ∀ z₁ ∈ upsilonSet p n α β, ∀ z₂ ∈ upsilonSet p n α β, z₁ ≤ z₂ →
      F k z₁ - F k z₂ ≤ T k * (z₁ - z₂))
    (hM : ∀ m ∈ unionJ p n d, M m < 1)
    (hL : ∀ m ∈ unionJ p n d, 0 < L m)
    (hg_lip : ∀ m ∈ unionJ p n d,
      ∀ y₁ ∈ lambdaSet p n d α β, ∀ y₂ ∈ lambdaSet p n d α β, y₁ ≤ y₂ →
      ∀ y₃ ∈ gammaSet p n α β, ∀ y₄ ∈ gammaSet p n α β, y₃ ≤ y₄ →
      g m y₁ y₃ - g m y₂ y₄ ≤ M m * (y₁ - y₂) + L m * (y₃ - y₄))
    {η₁ η₂ : ℕ → ℝ} (hη₁ : η₁ ∈ solInterval p n α β) (hη₂ : η₂ ∈ solInterval p n α β)
    (hle : ∀ m ∈ domainGrid n p, η₁ m ≤ η₂ m) :
    ∀ m ∈ domainGrid n p,
      iterOp p n d f F g x₀ P K T M L η₁ m ≤ iterOp p n d f F g x₀ P K T M L η₂ m := by
  have hK_ne : ∀ m ∈ unionI p n d, K m ≠ 1 := fun m hm ↦ (hK m hm).ne
  have hM_ne : ∀ m ∈ unionJ p n d, M m ≠ 1 := fun m hm ↦ (hM m hm).ne
  have hu₁ := isIterLinearSol_iterOp h f F g x₀ P K T M L hK_ne hM_ne η₁
  have hu₂ := isIterLinearSol_iterOp h f F g x₀ P K T M L hK_ne hM_ne η₂
  let w : ℕ → ℝ := fun m ↦
    iterOp p n d f F g x₀ P K T M L η₁ m - iterOp p n d f F g x₀ P K T M L η₂ m
  have hw : ∀ m ∈ domainGrid n p, w m ≤ 0 := by
    refine nonpos_of_linear_ineq h
      (fun m hm ↦ div_pos (hP m hm) (sub_pos.mpr (hK m hm)))
      hT hM hL ?_ ?_ ?_ ?_
    · intro m hm
      have hlip := hf_lip m hm
        (η₁ m) (mem_omegaOne_of_mem_solInterval h hη₁ hm)
        (η₂ m) (mem_omegaOne_of_mem_solInterval h hη₂ hm)
        (hle m (mem_domainGrid_of_mem_unionI h hm))
        (η₁ (m + 1)) (mem_omegaTwo_of_mem_solInterval h hη₁ hm)
        (η₂ (m + 1)) (mem_omegaTwo_of_mem_solInterval h hη₂ hm)
        (hle (m + 1) (succ_mem_domainGrid_of_mem_unionI h hm))
      have h1 := hu₁.step_eq hm
      have h2 := hu₂.step_eq hm
      rw [psiFun_def] at h1 h2
      exact step_ineq_div_of_mul_le (hK m hm) (by dsimp [w]; linarith)
    · intro k hk
      have hlip := hF_lip k hk
        (η₁ (n k - 1)) (mem_upsilonSet_of_mem_solInterval h hη₁ hk)
        (η₂ (n k - 1)) (mem_upsilonSet_of_mem_solInterval h hη₂ hk)
        (hle (n k - 1) (pred_n_mem_domainGrid_of_mem_Icc h hk))
      have h1 := hu₁.impulse_eq hk
      have h2 := hu₂.impulse_eq hk
      rw [upsilonFun_def] at h1 h2
      dsimp [w]; linarith
    · intro k hk m hm
      have hmJ : m ∈ unionJ p n d := mem_unionJ_iff.mpr ⟨k, hk, hm⟩
      have hlip := hg_lip m hmJ
        (η₁ m) (mem_lambdaSet_of_mem_solInterval h hη₁ hmJ)
        (η₂ m) (mem_lambdaSet_of_mem_solInterval h hη₂ hmJ)
        (hle m (mem_domainGrid_of_mem_unionJ h hmJ))
        (η₁ (n k)) (mem_gammaSet_of_mem_solInterval h hη₁ hk)
        (η₂ (n k)) (mem_gammaSet_of_mem_solInterval h hη₂ hk)
        (hle (n k) (n_mem_domainGrid_of_mem_Icc h hk))
      have h1 := hu₁.active_eq hk hm
      have h2 := hu₂.active_eq hk hm
      rw [xiFun_def] at h1 h2
      dsimp [w]; linarith
    · have h1 := hu₁.init_eq
      have h2 := hu₂.init_eq
      dsimp [w]; linarith
  intro m hm
  linarith [hw m hm]

/-- Invariance of `solInterval p n α β` under `iterOp` when `α` is a lower solution, `β` is an
upper solution, and `α ≤ β` on `domainGrid n p`. -/
theorem iterOp_mem_solInterval {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ}
    {P K T M L α β : ℕ → ℝ}
    (hα : IsLowerSol p n d f F g x₀ α)
    (hβ : IsUpperSol p n d f F g x₀ β)
    (hαβ : ∀ m ∈ domainGrid n p, α m ≤ β m)
    (hP : ∀ m ∈ unionI p n d, 0 < P m)
    (hK : ∀ m ∈ unionI p n d, K m < 1)
    (hf_lip : ∀ m ∈ unionI p n d,
      ∀ x₁ ∈ omegaOne p n d α β, ∀ x₂ ∈ omegaOne p n d α β, x₁ ≤ x₂ →
      ∀ x₃ ∈ omegaTwo p n d α β, ∀ x₄ ∈ omegaTwo p n d α β, x₃ ≤ x₄ →
      f m x₁ x₃ - f m x₂ x₄ ≤ P m * (x₁ - x₂) + K m * (x₃ - x₄))
    (hT : ∀ k ∈ Finset.Icc 1 p, 0 < T k)
    (hF_lip : ∀ k ∈ Finset.Icc 1 p,
      ∀ z₁ ∈ upsilonSet p n α β, ∀ z₂ ∈ upsilonSet p n α β, z₁ ≤ z₂ →
      F k z₁ - F k z₂ ≤ T k * (z₁ - z₂))
    (hM : ∀ m ∈ unionJ p n d, M m < 1)
    (hL : ∀ m ∈ unionJ p n d, 0 < L m)
    (hg_lip : ∀ m ∈ unionJ p n d,
      ∀ y₁ ∈ lambdaSet p n d α β, ∀ y₂ ∈ lambdaSet p n d α β, y₁ ≤ y₂ →
      ∀ y₃ ∈ gammaSet p n α β, ∀ y₄ ∈ gammaSet p n α β, y₃ ≤ y₄ →
      g m y₁ y₃ - g m y₂ y₄ ≤ M m * (y₁ - y₂) + L m * (y₃ - y₄))
    {η : ℕ → ℝ} (hη : η ∈ solInterval p n α β) :
    iterOp p n d f F g x₀ P K T M L η ∈ solInterval p n α β := by
  intro m hm
  have hQα := le_iterOp_of_isLowerSol h hP hK hT hM hL hα m hm
  have hQβ := iterOp_le_of_isUpperSol h hP hK hT hM hL hβ m hm
  have hmono₁ := iterOp_monoOn_solInterval h x₀ hP hK hf_lip hT hF_lip hM hL hg_lip
    (lower_mem_solInterval hαβ) hη (fun r hr ↦ (hη r hr).1) m hm
  have hmono₂ := iterOp_monoOn_solInterval h x₀ hP hK hf_lip hT hF_lip hM hL hg_lip
    hη (upper_mem_solInterval hαβ) (fun r hr ↦ (hη r hr).2) m hm
  exact ⟨hQα.trans hmono₁, hmono₂.trans hQβ⟩

/-- If `η ∈ solInterval p n α β` is a lower solution whose image `iterOp ... η` lies in
`solInterval p n α β`, then `iterOp ... η` is also a lower solution. -/
theorem isLowerSol_iterOp {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ}
    {P K T M L α β : ℕ → ℝ}
    (hP : ∀ m ∈ unionI p n d, 0 < P m)
    (hK : ∀ m ∈ unionI p n d, K m < 1)
    (hf_lip : ∀ m ∈ unionI p n d,
      ∀ x₁ ∈ omegaOne p n d α β, ∀ x₂ ∈ omegaOne p n d α β, x₁ ≤ x₂ →
      ∀ x₃ ∈ omegaTwo p n d α β, ∀ x₄ ∈ omegaTwo p n d α β, x₃ ≤ x₄ →
      f m x₁ x₃ - f m x₂ x₄ ≤ P m * (x₁ - x₂) + K m * (x₃ - x₄))
    (hT : ∀ k ∈ Finset.Icc 1 p, 0 < T k)
    (hF_lip : ∀ k ∈ Finset.Icc 1 p,
      ∀ z₁ ∈ upsilonSet p n α β, ∀ z₂ ∈ upsilonSet p n α β, z₁ ≤ z₂ →
      F k z₁ - F k z₂ ≤ T k * (z₁ - z₂))
    (hM : ∀ m ∈ unionJ p n d, M m < 1)
    (hL : ∀ m ∈ unionJ p n d, 0 < L m)
    (hg_lip : ∀ m ∈ unionJ p n d,
      ∀ y₁ ∈ lambdaSet p n d α β, ∀ y₂ ∈ lambdaSet p n d α β, y₁ ≤ y₂ →
      ∀ y₃ ∈ gammaSet p n α β, ∀ y₄ ∈ gammaSet p n α β, y₃ ≤ y₄ →
      g m y₁ y₃ - g m y₂ y₄ ≤ M m * (y₁ - y₂) + L m * (y₃ - y₄))
    {η : ℕ → ℝ} (hη_int : η ∈ solInterval p n α β)
    (hη_low : IsLowerSol p n d f F g x₀ η)
    (hQ_int : iterOp p n d f F g x₀ P K T M L η ∈ solInterval p n α β) :
    IsLowerSol p n d f F g x₀ (iterOp p n d f F g x₀ P K T M L η) := by
  have hK_ne : ∀ m ∈ unionI p n d, K m ≠ 1 := fun m hm ↦ (hK m hm).ne
  have hM_ne : ∀ m ∈ unionJ p n d, M m ≠ 1 := fun m hm ↦ (hM m hm).ne
  have hu := isIterLinearSol_iterOp h f F g x₀ P K T M L hK_ne hM_ne η
  have hle := le_iterOp_of_isLowerSol h hP hK hT hM hL hη_low
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    have hlip := hf_lip m hm
      (η m) (mem_omegaOne_of_mem_solInterval h hη_int hm)
      (iterOp p n d f F g x₀ P K T M L η m) (mem_omegaOne_of_mem_solInterval h hQ_int hm)
      (hle m (mem_domainGrid_of_mem_unionI h hm))
      (η (m + 1)) (mem_omegaTwo_of_mem_solInterval h hη_int hm)
      (iterOp p n d f F g x₀ P K T M L η (m + 1)) (mem_omegaTwo_of_mem_solInterval h hQ_int hm)
      (hle (m + 1) (succ_mem_domainGrid_of_mem_unionI h hm))
    have hstep := hu.step_eq hm
    rw [psiFun_def] at hstep
    linarith
  · intro k hk
    have hlip := hF_lip k hk
      (η (n k - 1)) (mem_upsilonSet_of_mem_solInterval h hη_int hk)
      (iterOp p n d f F g x₀ P K T M L η (n k - 1))
      (mem_upsilonSet_of_mem_solInterval h hQ_int hk)
      (hle (n k - 1) (pred_n_mem_domainGrid_of_mem_Icc h hk))
    have himp := hu.impulse_eq hk
    rw [upsilonFun_def] at himp
    linarith
  · intro k hk m hm
    have hmJ : m ∈ unionJ p n d := mem_unionJ_iff.mpr ⟨k, hk, hm⟩
    have hlip := hg_lip m hmJ
      (η m) (mem_lambdaSet_of_mem_solInterval h hη_int hmJ)
      (iterOp p n d f F g x₀ P K T M L η m) (mem_lambdaSet_of_mem_solInterval h hQ_int hmJ)
      (hle m (mem_domainGrid_of_mem_unionJ h hmJ))
      (η (n k)) (mem_gammaSet_of_mem_solInterval h hη_int hk)
      (iterOp p n d f F g x₀ P K T M L η (n k)) (mem_gammaSet_of_mem_solInterval h hQ_int hk)
      (hle (n k) (n_mem_domainGrid_of_mem_Icc h hk))
    have hact := hu.active_eq hk hm
    rw [xiFun_def] at hact
    linarith
  · exact hu.init_eq.le

/-- If `η ∈ solInterval p n α β` is an upper solution whose image `iterOp ... η` lies in
`solInterval p n α β`, then `iterOp ... η` is also an upper solution. -/
theorem isUpperSol_iterOp {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ}
    {P K T M L α β : ℕ → ℝ}
    (hP : ∀ m ∈ unionI p n d, 0 < P m)
    (hK : ∀ m ∈ unionI p n d, K m < 1)
    (hf_lip : ∀ m ∈ unionI p n d,
      ∀ x₁ ∈ omegaOne p n d α β, ∀ x₂ ∈ omegaOne p n d α β, x₁ ≤ x₂ →
      ∀ x₃ ∈ omegaTwo p n d α β, ∀ x₄ ∈ omegaTwo p n d α β, x₃ ≤ x₄ →
      f m x₁ x₃ - f m x₂ x₄ ≤ P m * (x₁ - x₂) + K m * (x₃ - x₄))
    (hT : ∀ k ∈ Finset.Icc 1 p, 0 < T k)
    (hF_lip : ∀ k ∈ Finset.Icc 1 p,
      ∀ z₁ ∈ upsilonSet p n α β, ∀ z₂ ∈ upsilonSet p n α β, z₁ ≤ z₂ →
      F k z₁ - F k z₂ ≤ T k * (z₁ - z₂))
    (hM : ∀ m ∈ unionJ p n d, M m < 1)
    (hL : ∀ m ∈ unionJ p n d, 0 < L m)
    (hg_lip : ∀ m ∈ unionJ p n d,
      ∀ y₁ ∈ lambdaSet p n d α β, ∀ y₂ ∈ lambdaSet p n d α β, y₁ ≤ y₂ →
      ∀ y₃ ∈ gammaSet p n α β, ∀ y₄ ∈ gammaSet p n α β, y₃ ≤ y₄ →
      g m y₁ y₃ - g m y₂ y₄ ≤ M m * (y₁ - y₂) + L m * (y₃ - y₄))
    {η : ℕ → ℝ} (hη_int : η ∈ solInterval p n α β)
    (hη_upp : IsUpperSol p n d f F g x₀ η)
    (hQ_int : iterOp p n d f F g x₀ P K T M L η ∈ solInterval p n α β) :
    IsUpperSol p n d f F g x₀ (iterOp p n d f F g x₀ P K T M L η) := by
  have hK_ne : ∀ m ∈ unionI p n d, K m ≠ 1 := fun m hm ↦ (hK m hm).ne
  have hM_ne : ∀ m ∈ unionJ p n d, M m ≠ 1 := fun m hm ↦ (hM m hm).ne
  have hu := isIterLinearSol_iterOp h f F g x₀ P K T M L hK_ne hM_ne η
  have hle := iterOp_le_of_isUpperSol h hP hK hT hM hL hη_upp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    have hlip := hf_lip m hm
      (iterOp p n d f F g x₀ P K T M L η m) (mem_omegaOne_of_mem_solInterval h hQ_int hm)
      (η m) (mem_omegaOne_of_mem_solInterval h hη_int hm)
      (hle m (mem_domainGrid_of_mem_unionI h hm))
      (iterOp p n d f F g x₀ P K T M L η (m + 1)) (mem_omegaTwo_of_mem_solInterval h hQ_int hm)
      (η (m + 1)) (mem_omegaTwo_of_mem_solInterval h hη_int hm)
      (hle (m + 1) (succ_mem_domainGrid_of_mem_unionI h hm))
    have hstep := hu.step_eq hm
    rw [psiFun_def] at hstep
    linarith
  · intro k hk
    have hlip := hF_lip k hk
      (iterOp p n d f F g x₀ P K T M L η (n k - 1))
      (mem_upsilonSet_of_mem_solInterval h hQ_int hk)
      (η (n k - 1)) (mem_upsilonSet_of_mem_solInterval h hη_int hk)
      (hle (n k - 1) (pred_n_mem_domainGrid_of_mem_Icc h hk))
    have himp := hu.impulse_eq hk
    rw [upsilonFun_def] at himp
    linarith
  · intro k hk m hm
    have hmJ : m ∈ unionJ p n d := mem_unionJ_iff.mpr ⟨k, hk, hm⟩
    have hlip := hg_lip m hmJ
      (iterOp p n d f F g x₀ P K T M L η m) (mem_lambdaSet_of_mem_solInterval h hQ_int hmJ)
      (η m) (mem_lambdaSet_of_mem_solInterval h hη_int hmJ)
      (hle m (mem_domainGrid_of_mem_unionJ h hmJ))
      (iterOp p n d f F g x₀ P K T M L η (n k)) (mem_gammaSet_of_mem_solInterval h hQ_int hk)
      (η (n k)) (mem_gammaSet_of_mem_solInterval h hη_int hk)
      (hle (n k) (n_mem_domainGrid_of_mem_Icc h hk))
    have hact := hu.active_eq hk hm
    rw [xiFun_def] at hact
    linarith
  · exact hu.init_eq.ge

end Papers.arxiv_1702_02770
end
