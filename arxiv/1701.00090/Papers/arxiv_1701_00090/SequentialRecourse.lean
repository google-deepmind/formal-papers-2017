module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Shang, Felix T. S. Chan, Stephen Karungaru,
   Kenji Terada, Zuren Feng, and Liangjun Ke, "Two-stage robust optimization for orienteering
   problem with stochastic weights", arXiv:1701.00090 (v1), https://arxiv.org/abs/1701.00090.
   Original paper copyright (c) 2016–2017 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1701_00090.Deterministic

/-!
# Sequential Recourse Model and Forward Checking Algorithm

Formalization of the sequential recourse MILP (`Recourse-Sequential`) and the linear-time
Forward Checking algorithm for the two-stage orienteering problem with stochastic weights (`OPSW`),
following Section 3.1 of Ke Shang, Felix T. S. Chan, Stephen Karungaru, Kenji Terada, Zuren Feng,
and Liangjun Ke, *Two-stage robust optimization for orienteering problem with stochastic weights*
(`2ro.tex`, `arXiv:1701.00090v1`).

## Main declarations

- **Recourse-Sequential MILP (`\label{eq:rs}`, `\eqref{eq:re1}`, `\eqref{2rm1:1}`--`8`)**:
  `Orienteering.prevXPosSum`, `Orienteering.rsPrefixSum`, `Orienteering.rsReturnSum`,
  `Orienteering.IsRSFeasible`, `Orienteering.rsObj`, `Orienteering.rsValue`,
  `Orienteering.IsRSOptimal`, `Orienteering.IsRSOptimal.rsObj_eq_rsValue`,
  `Orienteering.finite_isRSFeasible_vars`, `Orienteering.exists_isRSOptimal_of_nonempty`,
  `Orienteering.rsValue_antitone_weight`.
- **Canonical path assignment and Forward Checking (`\label{algorithm:1}`)**:
  `Orienteering.canonicalTourXPos`, `Orienteering.isBinary_canonicalTourXPos`,
  `Orienteering.canonicalTourXPos_le_xPos`, `Orienteering.rsPrefixSum_canonicalTourXPos`,
  `Orienteering.rsReturnSum_canonicalTourXPos`, `Orienteering.forwardCheckingCutoff`,
  `Orienteering.forwardCheckingRecourse`,
  `Orienteering.forwardCheckingRecourse_of_no_violation`,
  `Orienteering.forwardCheckingRecourse_of_cutoff`,
  `Orienteering.forwardCheckingRecourse_antitone_weight`, `Orienteering.canonicalSeqZ`,
  `Orienteering.canonicalSeqY`, `Orienteering.isRSFeasible_canonical`,
  `Orienteering.isRSOptimal_canonical`, `Orienteering.rsValue_eq_forwardCheckingRecourse`,
  `Orienteering.rsValue_tourArcFlow_antitone_weight`.
- **Non-vacuity witness**: `Orienteering.exists_rsValue_eq_forwardChecking_fin2`.

## Source correspondence

- Section 3.1 (`\label{eq:rs}`, `\eqref{eq:re1}`, `\eqref{2rm1:1}`–`\eqref{2rm1:8}`,
  `\label{algorithm:1}`): `Orienteering.IsRSFeasible`, `Orienteering.rsObj`,
  `Orienteering.rsValue`, `Orienteering.IsRSOptimal`, `Orienteering.forwardCheckingCutoff`,
  `Orienteering.forwardCheckingRecourse`, `Orienteering.isRSFeasible_canonical`,
  `Orienteering.isRSOptimal_canonical`, and `Orienteering.rsValue_eq_forwardCheckingRecourse`.

-/

@[expose] public section

namespace Papers.arxiv_1701_00090.Orienteering

open PaperLib

/-! ### Recourse-Sequential MILP (`Recourse-Sequential`) -/

section SequentialRecourseMILP

variable {N : Type*} [Fintype N]

/-- Predecessor incoming flow sum `∑_{l ∈ N^+} x_{l i (k - 1)}` for position `k` (`0` when
`k = 0`). -/
def prevXPosSum (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ)
    (i : N) (k : Fin (Fintype.card N)) : ℝ :=
  if h : 0 < k.1 then ∑ l : Option N, xPos l (some i) ⟨k.1 - 1, by omega⟩ else 0
lemma prevXPosSum_def (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ)
    (i : N) (k : Fin (Fintype.card N)) : prevXPosSum xPos i k =
      if h : 0 < k.1 then ∑ l : Option N, xPos l (some i) ⟨k.1 - 1, by omega⟩ else 0 := rfl

@[simp]
lemma prevXPosSum_zero [NeZero (Fintype.card N)]
    (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ) (i : N) :
    prevXPosSum xPos i 0 = 0 := by rw [prevXPosSum_def]; simp

lemma prevXPosSum_mk_zero (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ)
    (i : N) (h : 0 < Fintype.card N) : prevXPosSum xPos i ⟨0, h⟩ = 0 := by
  rw [prevXPosSum_def]; simp

@[simp]
lemma prevXPosSum_succ (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ)
    (i : N) {m : ℕ} (hm : m + 1 < Fintype.card N) :
    prevXPosSum xPos i ⟨m + 1, hm⟩ = ∑ l : Option N, xPos l (some i) ⟨m, by omega⟩ := by
  rw [prevXPosSum_def]; simp

lemma prevXPosSum_of_pos (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ)
    (i : N) {k : Fin (Fintype.card N)} (hk : 0 < k.1) :
    prevXPosSum xPos i k = ∑ l : Option N, xPos l (some i) ⟨k.1 - 1, by omega⟩ := by
  rw [prevXPosSum_def]; simp [hk]

/-- Prefix realized arc length `∑_{r=0}^K ∑_{(i,j) ∈ A} d_{ij} x_{ij(r+1)}` over `a ≠ b`. -/
noncomputable def rsPrefixSum (d : Option N → Option N → ℝ)
    (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ) (K : Fin (Fintype.card N)) : ℝ :=
  ∑ r ∈ Finset.Iic K, ∑ a : Option N, ∑ b : Option N,
    @ite ℝ (a = b) (Classical.propDecidable _) 0 (d a b * xPos a b r)
lemma rsPrefixSum_def (d : Option N → Option N → ℝ)
    (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ) (K : Fin (Fintype.card N)) :
    rsPrefixSum d xPos K = ∑ r ∈ Finset.Iic K, ∑ a : Option N, ∑ b : Option N,
      @ite ℝ (a = b) (Classical.propDecidable _) 0 (d a b * xPos a b r) := rfl

/-- Exact range-sum rewrite for `rsPrefixSum`. -/
theorem rsPrefixSum_eq_sum_range (d : Option N → Option N → ℝ)
    (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ) (K : Fin (Fintype.card N)) :
    rsPrefixSum d xPos K = ∑ r ∈ Finset.range (K.1 + 1), if hr : r < Fintype.card N then
        ∑ a : Option N, ∑ b : Option N,
          @ite ℝ (a = b) (Classical.propDecidable _) 0 (d a b * xPos a b ⟨r, hr⟩) else 0 := by
  rw [rsPrefixSum_def]
  refine Finset.sum_bij (fun r _ ↦ r.1)
    (fun r hr ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hr))))
    (fun _ _ _ _ h ↦ Fin.ext h) (fun r hr ↦ ?_) (fun r _ ↦ by simp [r.isLt])
  have hle : r ≤ K.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  exact ⟨⟨r, hle.trans_lt K.isLt⟩, Finset.mem_Iic.mpr hle, rfl⟩

/-- Monotonicity of `rsPrefixSum` in `xPos` under nonnegative off-diagonal arc weights. -/
theorem rsPrefixSum_mono_xPos {d : Option N → Option N → ℝ}
    {xPos₁ xPos₂ : Option N → Option N → Fin (Fintype.card N) → ℝ}
    (hd : ∀ a b : Option N, a ≠ b → 0 ≤ d a b) (hx : ∀ a b k, xPos₁ a b k ≤ xPos₂ a b k)
    (K : Fin (Fintype.card N)) : rsPrefixSum d xPos₁ K ≤ rsPrefixSum d xPos₂ K := by
  rw [rsPrefixSum_def, rsPrefixSum_def]
  refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  split_ifs with h <;> [exact le_rfl; exact mul_le_mul_of_nonneg_left (hx a b r) (hd a b h)]

/-- Monotonicity of `rsPrefixSum` in arc weights `d` when `xPos` is nonnegative. -/
theorem rsPrefixSum_mono_weight {d₁ d₂ : Option N → Option N → ℝ}
    {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ}
    (hd : ∀ a b : Option N, d₁ a b ≤ d₂ a b) (hx : ∀ a b k, 0 ≤ xPos a b k)
    (K : Fin (Fintype.card N)) : rsPrefixSum d₁ xPos K ≤ rsPrefixSum d₂ xPos K := by
  rw [rsPrefixSum_def, rsPrefixSum_def]
  refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  split_ifs <;> [exact le_rfl; exact mul_le_mul_of_nonneg_right (hd a b) (hx a b r)]

/-- Expected depot-return arc term `∑_{(i,j) ∈ A} \bar{d}_{j0} x_{ij(K+1)}` over `a ≠ b`. -/
noncomputable def rsReturnSum (dBar : Option N → Option N → ℝ)
    (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ) (K : Fin (Fintype.card N)) : ℝ :=
  ∑ a : Option N, ∑ b : Option N,
    @ite ℝ (a = b) (Classical.propDecidable _) 0 (dBar b none * xPos a b K)
lemma rsReturnSum_def (dBar : Option N → Option N → ℝ)
    (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ) (K : Fin (Fintype.card N)) :
    rsReturnSum dBar xPos K = ∑ a : Option N, ∑ b : Option N,
      @ite ℝ (a = b) (Classical.propDecidable _) 0 (dBar b none * xPos a b K) := rfl

/-- Monotonicity of `rsReturnSum` in `xPos` under nonnegative depot-return weights. -/
theorem rsReturnSum_mono_xPos {dBar : Option N → Option N → ℝ}
    {xPos₁ xPos₂ : Option N → Option N → Fin (Fintype.card N) → ℝ}
    (hdBar : ∀ b : Option N, 0 ≤ dBar b none) (hx : ∀ a b k, xPos₁ a b k ≤ xPos₂ a b k)
    (K : Fin (Fintype.card N)) : rsReturnSum dBar xPos₁ K ≤ rsReturnSum dBar xPos₂ K := by
  rw [rsReturnSum_def, rsReturnSum_def]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  split_ifs <;> [exact le_rfl; exact mul_le_mul_of_nonneg_left (hx a b K) (hdBar b)]

/-- Monotonicity of `rsReturnSum` in return weights `dBar · none` when `xPos` is nonnegative. -/
theorem rsReturnSum_mono_weight {dBar₁ dBar₂ : Option N → Option N → ℝ}
    {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ}
    (hdBar : ∀ b : Option N, dBar₁ b none ≤ dBar₂ b none) (hx : ∀ a b k, 0 ≤ xPos a b k)
    (K : Fin (Fintype.card N)) : rsReturnSum dBar₁ xPos K ≤ rsReturnSum dBar₂ xPos K := by
  rw [rsReturnSum_def, rsReturnSum_def]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  split_ifs <;> [exact le_rfl; exact mul_le_mul_of_nonneg_right (hdBar b) (hx a b K)]

/-- Feasibility predicate for the sequential recourse MILP (`Recourse-Sequential`). -/
def IsRSFeasible (dBar d : Option N → Option N → ℝ) (L M : ℝ) (x : Option N → Option N → ℝ)
    (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ) (y : N → ℝ)
    (z : Fin (Fintype.card N) → ℝ) : Prop :=
  (∀ j : N, ∀ h : 0 < Fintype.card N, x none (some j) ≤ xPos none (some j) ⟨0, h⟩) ∧
  (∀ i j : N, ∀ k : Fin (Fintype.card N),
    x (some i) (some j) + prevXPosSum xPos i k - 1 ≤ xPos (some i) (some j) k) ∧
  (∀ K : Fin (Fintype.card N), rsPrefixSum d xPos K + rsReturnSum dBar xPos K ≤ L + M * z K) ∧
  (∀ k : Fin (Fintype.card N), ∀ hk : k.1 + 1 < Fintype.card N, z k ≤ z ⟨k.1 + 1, hk⟩) ∧
  (∀ j : N, ∀ k : Fin (Fintype.card N), (∑ i : Option N, xPos i (some j) k) + z k - 1 ≤ y j) ∧
  (∀ a b k, Optimization.IsBinary (xPos a b k)) ∧
  (∀ i, Optimization.IsBinary (y i)) ∧ (∀ k, Optimization.IsBinary (z k))
lemma isRSFeasible_def (dBar d : Option N → Option N → ℝ) (L M : ℝ) (x : Option N → Option N → ℝ)
    (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ) (y : N → ℝ)
    (z : Fin (Fintype.card N) → ℝ) : IsRSFeasible dBar d L M x xPos y z =
      ((∀ j : N, ∀ h : 0 < Fintype.card N, x none (some j) ≤ xPos none (some j) ⟨0, h⟩) ∧
      (∀ i j : N, ∀ k : Fin (Fintype.card N),
        x (some i) (some j) + prevXPosSum xPos i k - 1 ≤ xPos (some i) (some j) k) ∧
      (∀ K : Fin (Fintype.card N), rsPrefixSum d xPos K + rsReturnSum dBar xPos K ≤ L + M * z K) ∧
      (∀ k : Fin (Fintype.card N), ∀ hk : k.1 + 1 < Fintype.card N, z k ≤ z ⟨k.1 + 1, hk⟩) ∧
      (∀ j : N, ∀ k : Fin (Fintype.card N), (∑ i : Option N, xPos i (some j) k) + z k - 1 ≤ y j) ∧
      (∀ a b k, Optimization.IsBinary (xPos a b k)) ∧
      (∀ i, Optimization.IsBinary (y i)) ∧ (∀ k, Optimization.IsBinary (z k))) := rfl
@[simp, grind =]
lemma isRSFeasible_iff {dBar d : Option N → Option N → ℝ} {L M : ℝ} {x : Option N → Option N → ℝ}
    {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ} {y : N → ℝ}
    {z : Fin (Fintype.card N) → ℝ} : IsRSFeasible dBar d L M x xPos y z ↔
      (∀ j : N, ∀ h : 0 < Fintype.card N, x none (some j) ≤ xPos none (some j) ⟨0, h⟩) ∧
      (∀ i j : N, ∀ k : Fin (Fintype.card N),
        x (some i) (some j) + prevXPosSum xPos i k - 1 ≤ xPos (some i) (some j) k) ∧
      (∀ K : Fin (Fintype.card N), rsPrefixSum d xPos K + rsReturnSum dBar xPos K ≤ L + M * z K) ∧
      (∀ k : Fin (Fintype.card N), ∀ hk : k.1 + 1 < Fintype.card N, z k ≤ z ⟨k.1 + 1, hk⟩) ∧
      (∀ j : N, ∀ k : Fin (Fintype.card N), (∑ i : Option N, xPos i (some j) k) + z k - 1 ≤ y j) ∧
      (∀ a b k, Optimization.IsBinary (xPos a b k)) ∧
      (∀ i, Optimization.IsBinary (y i)) ∧ (∀ k, Optimization.IsBinary (z k)) := Iff.rfl

section RSProjections
variable {dBar d : Option N → Option N → ℝ} {L M : ℝ} {x : Option N → Option N → ℝ}
  {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ} {y : N → ℝ}
  {z : Fin (Fintype.card N) → ℝ}
lemma IsRSFeasible.xPos_0j1 (h : IsRSFeasible dBar d L M x xPos y z) (j : N)
    (hp : 0 < Fintype.card N) : x none (some j) ≤ xPos none (some j) ⟨0, hp⟩ := h.1 j hp
lemma IsRSFeasible.xPos_step (h : IsRSFeasible dBar d L M x xPos y z) (i j : N)
    (k : Fin (Fintype.card N)) :
    x (some i) (some j) + prevXPosSum xPos i k - 1 ≤ xPos (some i) (some j) k := h.2.1 i j k
lemma IsRSFeasible.length_bound (h : IsRSFeasible dBar d L M x xPos y z)
    (K : Fin (Fintype.card N)) :
    rsPrefixSum d xPos K + rsReturnSum dBar xPos K ≤ L + M * z K := h.2.2.1 K
lemma IsRSFeasible.z_mono (h : IsRSFeasible dBar d L M x xPos y z) (k : Fin (Fintype.card N))
    (hk : k.1 + 1 < Fintype.card N) : z k ≤ z ⟨k.1 + 1, hk⟩ := h.2.2.2.1 k hk
lemma IsRSFeasible.y_reach (h : IsRSFeasible dBar d L M x xPos y z) (j : N)
    (k : Fin (Fintype.card N)) :
    (∑ i : Option N, xPos i (some j) k) + z k - 1 ≤ y j := h.2.2.2.2.1 j k
lemma IsRSFeasible.xPos_bin (h : IsRSFeasible dBar d L M x xPos y z) (a b : Option N)
    (k : Fin (Fintype.card N)) : Optimization.IsBinary (xPos a b k) := h.2.2.2.2.2.1 a b k
lemma IsRSFeasible.y_bin (h : IsRSFeasible dBar d L M x xPos y z) (i : N) :
    Optimization.IsBinary (y i) := h.2.2.2.2.2.2.1 i
lemma IsRSFeasible.z_bin (h : IsRSFeasible dBar d L M x xPos y z) (k : Fin (Fintype.card N)) :
    Optimization.IsBinary (z k) := h.2.2.2.2.2.2.2 k

/-- Monotonicity of `z` across arbitrary ordered indices `k₁ ≤ k₂`. -/
lemma IsRSFeasible.z_mono_le (h : IsRSFeasible dBar d L M x xPos y z)
    {k₁ k₂ : Fin (Fintype.card N)} (hle : k₁ ≤ k₂) : z k₁ ≤ z k₂ := by
  have haux : ∀ d : ℕ, ∀ (hd : k₁.1 + d < Fintype.card N), z k₁ ≤ z ⟨k₁.1 + d, hd⟩ := by
    intro d; induction d with
    | zero => intro hd; exact le_of_eq (congrArg z (Fin.ext rfl))
    | succ m ih => intro hd; exact (ih (by omega)).trans (h.z_mono ⟨k₁.1 + m, by omega⟩ hd)
  have hdiff := haux (k₂.1 - k₁.1) (by omega)
  rw [show (⟨k₁.1 + (k₂.1 - k₁.1), by omega⟩ : Fin (Fintype.card N)) = k₂ from
    Fin.ext (Nat.add_sub_cancel' hle)] at hdiff; exact hdiff
end RSProjections

/-- Decreasing realized or depot-return weights preserves `IsRSFeasible`. -/
theorem IsRSFeasible.mono_weight {dBar₁ dBar₂ d₁ d₂ : Option N → Option N → ℝ} {L M : ℝ}
    {x : Option N → Option N → ℝ} {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ}
    {y : N → ℝ} {z : Fin (Fintype.card N) → ℝ} (hd : ∀ a b : Option N, d₁ a b ≤ d₂ a b)
    (hdBar : ∀ a : Option N, dBar₁ a none ≤ dBar₂ a none)
    (h : IsRSFeasible dBar₂ d₂ L M x xPos y z) : IsRSFeasible dBar₁ d₁ L M x xPos y z := by
  refine ⟨h.xPos_0j1, h.xPos_step, fun K ↦ ?_, h.z_mono, h.y_reach, h.xPos_bin, h.y_bin, h.z_bin⟩
  have hx0 : ∀ a b k, 0 ≤ xPos a b k := fun a b k ↦ (h.xPos_bin a b k).nonneg
  exact (add_le_add (rsPrefixSum_mono_weight hd hx0 K) (rsReturnSum_mono_weight hdBar hx0 K)).trans
    (h.length_bound K)

/-- Second-stage sequential recourse objective `- ∑ i, s i * y i`. -/
def rsObj (s : N → ℝ) (y : N → ℝ) : ℝ := - ∑ i : N, s i * y i
lemma rsObj_def (s : N → ℝ) (y : N → ℝ) : rsObj s y = - ∑ i : N, s i * y i := rfl

/-- Antitonicity of `rsObj` in `y` when node scores `s` are nonnegative. -/
theorem rsObj_antitone {s y₁ y₂ : N → ℝ} (hs : ∀ i, 0 ≤ s i) (hy : ∀ i, y₁ i ≤ y₂ i) :
    rsObj s y₂ ≤ rsObj s y₁ := by
  rw [rsObj_def, rsObj_def, neg_le_neg_iff]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hy i) (hs i)

/-- Optimal value `RS(x, d)` of the `Recourse-Sequential` MILP. -/
noncomputable def rsValue (s : N → ℝ) (dBar d : Option N → Option N → ℝ) (L M : ℝ)
    (x : Option N → Option N → ℝ) : ℝ :=
  sSup {v | ∃ xPos y z, IsRSFeasible dBar d L M x xPos y z ∧ v = rsObj s y}
lemma rsValue_def (s : N → ℝ) (dBar d : Option N → Option N → ℝ) (L M : ℝ)
    (x : Option N → Option N → ℝ) : rsValue s dBar d L M x =
      sSup {v | ∃ xPos y z, IsRSFeasible dBar d L M x xPos y z ∧ v = rsObj s y} := rfl

/-- Optimality predicate for a `Recourse-Sequential` feasible triple `(xPos, y, z)`. -/
def IsRSOptimal (s : N → ℝ) (dBar d : Option N → Option N → ℝ) (L M : ℝ)
    (x : Option N → Option N → ℝ) (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ)
    (y : N → ℝ) (z : Fin (Fintype.card N) → ℝ) : Prop :=
  IsRSFeasible dBar d L M x xPos y z ∧
    ∀ xPos' y' z', IsRSFeasible dBar d L M x xPos' y' z' → rsObj s y' ≤ rsObj s y
lemma isRSOptimal_def (s : N → ℝ) (dBar d : Option N → Option N → ℝ) (L M : ℝ)
    (x : Option N → Option N → ℝ) (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ)
    (y : N → ℝ) (z : Fin (Fintype.card N) → ℝ) : IsRSOptimal s dBar d L M x xPos y z =
      (IsRSFeasible dBar d L M x xPos y z ∧
        ∀ xPos' y' z', IsRSFeasible dBar d L M x xPos' y' z' → rsObj s y' ≤ rsObj s y) := rfl
@[simp, grind =]
lemma isRSOptimal_iff {s : N → ℝ} {dBar d : Option N → Option N → ℝ} {L M : ℝ}
    {x : Option N → Option N → ℝ} {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ}
    {y : N → ℝ} {z : Fin (Fintype.card N) → ℝ} : IsRSOptimal s dBar d L M x xPos y z ↔
      IsRSFeasible dBar d L M x xPos y z ∧
        ∀ xPos' y' z', IsRSFeasible dBar d L M x xPos' y' z' → rsObj s y' ≤ rsObj s y := Iff.rfl

lemma IsRSOptimal.isRSFeasible {s : N → ℝ} {dBar d : Option N → Option N → ℝ} {L M : ℝ}
    {x : Option N → Option N → ℝ} {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ}
    {y : N → ℝ} {z : Fin (Fintype.card N) → ℝ} (h : IsRSOptimal s dBar d L M x xPos y z) :
    IsRSFeasible dBar d L M x xPos y z := h.1
lemma IsRSOptimal.le {s : N → ℝ} {dBar d : Option N → Option N → ℝ} {L M : ℝ}
    {x : Option N → Option N → ℝ} {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ}
    {y : N → ℝ} {z : Fin (Fintype.card N) → ℝ} (h : IsRSOptimal s dBar d L M x xPos y z)
    {xPos' : Option N → Option N → Fin (Fintype.card N) → ℝ} {y' : N → ℝ}
    {z' : Fin (Fintype.card N) → ℝ} (h' : IsRSFeasible dBar d L M x xPos' y' z') :
    rsObj s y' ≤ rsObj s y := h.2 xPos' y' z' h'

/-- Any optimal `Recourse-Sequential` solution attains `rsValue s dBar d L M x`. -/
theorem IsRSOptimal.rsObj_eq_rsValue {s : N → ℝ} {dBar d : Option N → Option N → ℝ} {L M : ℝ}
    {x : Option N → Option N → ℝ} {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ}
    {y : N → ℝ} {z : Fin (Fintype.card N) → ℝ} (h : IsRSOptimal s dBar d L M x xPos y z) :
    rsObj s y = rsValue s dBar d L M x := by
  have hg : IsGreatest {v | ∃ xPos' y' z', IsRSFeasible dBar d L M x xPos' y' z' ∧ v = rsObj s y'}
      (rsObj s y) := ⟨⟨xPos, y, z, h.isRSFeasible, rfl⟩, fun v ⟨_, _, _, h', e⟩ ↦ e ▸ h.le h'⟩
  rw [rsValue_def, hg.csSup_eq]

/-- Finiteness of the set of feasible `Recourse-Sequential` variable triples `(xPos, y, z)`. -/
theorem finite_isRSFeasible_vars (dBar d : Option N → Option N → ℝ) (L M : ℝ)
    (x : Option N → Option N → ℝ) : {t : (Option N → Option N → Fin (Fintype.card N) → ℝ) ×
      (N → ℝ) × (Fin (Fintype.card N) → ℝ) | IsRSFeasible dBar d L M x t.1 t.2.1 t.2.2}.Finite := by
  classical
  let decode : (Option N → Option N → Fin (Fintype.card N) → Bool) × (N → Bool) ×
      (Fin (Fintype.card N) → Bool) → (Option N → Option N → Fin (Fintype.card N) → ℝ) ×
      (N → ℝ) × (Fin (Fintype.card N) → ℝ) := fun b ↦
    (fun u v k ↦ if b.1 u v k then 1 else 0, fun i ↦ if b.2.1 i then 1 else 0,
      fun k ↦ if b.2.2 k then 1 else 0)
  refine (Set.finite_range decode).subset fun ⟨xPos, y, z⟩ h ↦ ?_
  have hf : IsRSFeasible dBar d L M x xPos y z := h
  refine ⟨(fun u v k ↦ decide (xPos u v k = 1), fun i ↦ decide (y i = 1), fun k ↦ decide (z k = 1)),
    Prod.ext (funext fun u ↦ funext fun v ↦ funext fun k ↦ ?_)
      (Prod.ext (funext fun i ↦ ?_) (funext fun k ↦ ?_))⟩
  · rcases hf.xPos_bin u v k with h0 | h1 <;> [simp [decode, h0]; simp [decode, h1]]
  · rcases hf.y_bin i with h0 | h1 <;> [simp [decode, h0]; simp [decode, h1]]
  · rcases hf.z_bin k with h0 | h1 <;> [simp [decode, h0]; simp [decode, h1]]

/-- Existence and attainment of an optimal `Recourse-Sequential` solution on nonempty regions. -/
theorem exists_isRSOptimal_of_nonempty (s : N → ℝ) (dBar d : Option N → Option N → ℝ) (L M : ℝ)
    (x : Option N → Option N → ℝ) (hne : ∃ xPos y z, IsRSFeasible dBar d L M x xPos y z) :
    ∃ xPos y z, IsRSOptimal s dBar d L M x xPos y z ∧ rsObj s y = rsValue s dBar d L M x := by
  have hSfin := finite_isRSFeasible_vars dBar d L M x
  obtain ⟨tStar, htStar_mem, htStar_max⟩ := hSfin.toFinset.exists_max_image (fun t ↦ rsObj s t.2.1)
    (let ⟨xPos, y, z, h⟩ := hne; ⟨(xPos, y, z), hSfin.mem_toFinset.mpr h⟩)
  have hopt : IsRSOptimal s dBar d L M x tStar.1 tStar.2.1 tStar.2.2 :=
    ⟨hSfin.mem_toFinset.mp htStar_mem,
      fun xPos' y' z' h' ↦ htStar_max (xPos', y', z') (hSfin.mem_toFinset.mpr h')⟩
  exact ⟨tStar.1, tStar.2.1, tStar.2.2, hopt, hopt.rsObj_eq_rsValue⟩

/-- Antitonicity of `rsValue` in realized and depot-return weights whenever `(dBar₂, d₂)` is
feasible. -/
theorem rsValue_antitone_weight (s : N → ℝ) {dBar₁ dBar₂ d₁ d₂ : Option N → Option N → ℝ}
    {L M : ℝ} {x : Option N → Option N → ℝ} (hd : ∀ a b : Option N, d₁ a b ≤ d₂ a b)
    (hdBar : ∀ a : Option N, dBar₁ a none ≤ dBar₂ a none)
    (hne : ∃ xPos y z, IsRSFeasible dBar₂ d₂ L M x xPos y z) :
    rsValue s dBar₂ d₂ L M x ≤ rsValue s dBar₁ d₁ L M x := by
  rw [rsValue_def, rsValue_def]
  have himg : {v | ∃ xPos y z, IsRSFeasible dBar₁ d₁ L M x xPos y z ∧ v = rsObj s y} =
      (fun t : (Option N → Option N → Fin (Fintype.card N) → ℝ) × (N → ℝ) ×
          (Fin (Fintype.card N) → ℝ) ↦ rsObj s t.2.1) ''
        {t | IsRSFeasible dBar₁ d₁ L M x t.1 t.2.1 t.2.2} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists]
    exact ⟨fun ⟨a, b, c, h, e⟩ ↦ ⟨a, b, c, h, e.symm⟩, fun ⟨a, b, c, h, e⟩ ↦ ⟨a, b, c, h, e.symm⟩⟩
  have hfin₁ : {v | ∃ xPos y z, IsRSFeasible dBar₁ d₁ L M x xPos y z ∧ v = rsObj s y}.Finite :=
    himg ▸ (finite_isRSFeasible_vars dBar₁ d₁ L M x).image _
  exact csSup_le_csSup hfin₁.bddAbove
    (let ⟨xPos, y, z, h⟩ := hne; ⟨rsObj s y, xPos, y, z, h, rfl⟩)
    (fun v ⟨xPos, y, z, h, he⟩ ↦ ⟨xPos, y, z, h.mono_weight hd hdBar, he⟩)

end SequentialRecourseMILP

/-! ### Canonical tour assignment and Forward Checking (`Algorithm 1`) -/

section ForwardChecking

/-- Canonical binary position-arc indicator `canonicalTourXPos T a b k` (`1` iff `k.1 < T.length`
and `(a, b) = ((tourNodes T)[k.1], some T[k.1])`). -/
noncomputable def canonicalTourXPos {N : Type*} [Fintype N] (T : List N)
    (a b : Option N) (k : Fin (Fintype.card N)) : ℝ :=
  @ite ℝ (∃ hk : k.1 < T.length,
    a = (Optimization.tourNodes T)[k.1]'(by simp; omega) ∧ b = some T[k.1])
    (Classical.propDecidable _) 1 0
lemma canonicalTourXPos_def {N : Type*} [Fintype N] (T : List N)
    (a b : Option N) (k : Fin (Fintype.card N)) : canonicalTourXPos T a b k =
      @ite ℝ (∃ hk : k.1 < T.length,
        a = (Optimization.tourNodes T)[k.1]'(by simp; omega) ∧ b = some T[k.1])
        (Classical.propDecidable _) 1 0 := rfl

/-- Every entry of `canonicalTourXPos T` is binary. -/
theorem isBinary_canonicalTourXPos {N : Type*} [Fintype N] (T : List N)
    (a b : Option N) (k : Fin (Fintype.card N)) :
    Optimization.IsBinary (canonicalTourXPos T a b k) :=
  @Optimization.isBinary_ite _ (Classical.propDecidable _)

@[simp, grind =]
lemma canonicalTourXPos_eq_one_iff {N : Type*} [Fintype N] {T : List N}
    {a b : Option N} {k : Fin (Fintype.card N)} : canonicalTourXPos T a b k = 1 ↔
      ∃ hk : k.1 < T.length,
        a = (Optimization.tourNodes T)[k.1]'(by simp; omega) ∧ b = some T[k.1] := by
  rw [canonicalTourXPos_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ by norm_num at h01, fun hk ↦ (h hk).elim⟩

@[simp, grind =]
lemma canonicalTourXPos_eq_zero_iff {N : Type*} [Fintype N] {T : List N}
    {a b : Option N} {k : Fin (Fintype.card N)} : canonicalTourXPos T a b k = 0 ↔
      ¬ ∃ hk : k.1 < T.length,
        a = (Optimization.tourNodes T)[k.1]'(by simp; omega) ∧ b = some T[k.1] := by
  rw [canonicalTourXPos_def]; split_ifs with h
  · exact ⟨fun h10 ↦ by norm_num at h10, fun hnh ↦ (hnh h).elim⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

lemma canonicalTourXPos_of_length_le {N : Type*} [Fintype N] {T : List N}
    (a b : Option N) {k : Fin (Fintype.card N)} (hk : T.length ≤ k.1) :
    canonicalTourXPos T a b k = 0 := canonicalTourXPos_eq_zero_iff.mpr fun ⟨hlt, _⟩ ↦ by omega

private lemma sum_canonicalTourXPos_in_le_one {N : Type*} [Fintype N] (T : List N) (j : N)
    (k : Fin (Fintype.card N)) : ∑ i : Option N, canonicalTourXPos T i (some j) k ≤ 1 := by
  classical
  by_cases hk : k.1 < T.length
  · have hle : ∑ i : Option N, canonicalTourXPos T i (some j) k ≤ ∑ i : Option N,
        if i = (Optimization.tourNodes T)[k.1]'(by simp; omega) then (1 : ℝ) else 0 :=
      Finset.sum_le_sum fun i _ ↦ by
        split_ifs with hi <;> [exact (isBinary_canonicalTourXPos T i (some j) k).le_one;
          rw [canonicalTourXPos_eq_zero_iff.mpr fun ⟨_, heq, _⟩ ↦ hi heq]]
    simpa using hle
  · rw [Finset.sum_eq_zero fun i _ ↦ canonicalTourXPos_of_length_le i (some j) (by omega)]
    exact zero_le_one

private lemma tourNodes_getElem_ne_some_getElem {N : Type*} {T : List N} (hnd : T.Nodup)
    {r : ℕ} (hr : r < T.length) : (Optimization.tourNodes T)[r]'(by simp; omega) ≠ some T[r] := by
  cases r with
  | zero => rw [Optimization.tourNodes_getElem_zero]; exact (Option.some_ne_none _).symm
  | succ m =>
    rw [Optimization.tourNodes_getElem_customer T (by omega)]
    exact fun heq ↦ (List.Nodup.getElem_inj_iff hnd).ne.mpr (by omega) (Option.some.inj heq)

/-- Every feasible `Recourse-Sequential` position assignment `xPos` for `Optimization.tourArcFlow T`
dominates `canonicalTourXPos T` coordinatewise. -/
theorem canonicalTourXPos_le_xPos {N : Type*} [Fintype N]
    {dBar d : Option N → Option N → ℝ} {L M : ℝ} {T : List N}
    {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ} {y : N → ℝ}
    {z : Fin (Fintype.card N) → ℝ}
    (hfeas : IsRSFeasible dBar d L M (Optimization.tourArcFlow T) xPos y z)
    (a b : Option N) (k : Fin (Fintype.card N)) : canonicalTourXPos T a b k ≤ xPos a b k := by
  by_cases hcan : canonicalTourXPos T a b k = 1
  · obtain ⟨hk, rfl, rfl⟩ := canonicalTourXPos_eq_one_iff.mp hcan
    have hstep_one : ∀ r : ℕ, (hr : r < T.length) → (hrc : r < Fintype.card N) →
        xPos ((Optimization.tourNodes T)[r]'(by simp; omega)) (some T[r]) ⟨r, hrc⟩ = 1 := by
      intro r; induction r with
      | zero =>
        intro hr hrc; rw [Optimization.tourNodes_getElem_zero]
        have harc : Optimization.IsTourArc T none (some T[0]) := by
          rw [Optimization.isTourArc_none_left_iff_of_ne_nil (List.ne_nil_of_length_pos hr),
            List.head_eq_getElem_zero]
        have hle := hfeas.xPos_0j1 T[0] hrc
        rw [Optimization.tourArcFlow_eq_one_iff.mpr harc] at hle
        exact le_antisymm (hfeas.xPos_bin _ _ _).le_one hle
      | succ m ih =>
        intro hr hrc; rw [Optimization.tourNodes_getElem_customer T (by omega)]
        have harc := Optimization.isTourArc_some_some_iff_getElem.mpr ⟨m, hr, rfl, rfl⟩
        have hprev_ge : 1 ≤ prevXPosSum xPos T[m] ⟨m + 1, hrc⟩ := by
          rw [prevXPosSum_succ]
          exact le_trans (ih (by omega) (by omega)).ge (Finset.single_le_sum
            (fun l _ ↦ (hfeas.xPos_bin l (some T[m]) ⟨m, by omega⟩).nonneg)
            (Finset.mem_univ ((Optimization.tourNodes T)[m]'(by simp; omega))))
        have hst := hfeas.xPos_step T[m] T[m + 1] ⟨m + 1, hrc⟩
        rw [Optimization.tourArcFlow_eq_one_iff.mpr harc] at hst
        exact le_antisymm (hfeas.xPos_bin _ _ _).le_one (by linarith)
    rw [hcan, hstep_one k.1 hk k.isLt]
  · rw [(isBinary_canonicalTourXPos T a b k).eq_zero_of_ne_one hcan]
    exact (hfeas.xPos_bin a b k).nonneg

private lemma sum_canonicalTourXPos_mul {N : Type*} [Fintype N] {T : List N} (hnd : T.Nodup)
    (g : Option N → Option N → ℝ) (k : Fin (Fintype.card N)) : ∑ a : Option N, ∑ b : Option N,
      @ite ℝ (a = b) (Classical.propDecidable _) 0 (g a b * canonicalTourXPos T a b k) =
      if hk : k.1 < T.length then
        g ((Optimization.tourNodes T)[k.1]'(by simp; omega)) (some T[k.1]) else 0 := by
  by_cases hk : k.1 < T.length
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_single ((Optimization.tourNodes T)[k.1]'(by simp; omega))
        (fun a _ ha0 ↦ Finset.sum_eq_zero fun b _ ↦ by split_ifs <;>
          [rfl; rw [canonicalTourXPos_eq_zero_iff.mpr fun ⟨_, ha, _⟩ ↦ ha0 ha, mul_zero]])
        (fun hmem ↦ (hmem (Finset.mem_univ _)).elim),
      Finset.sum_eq_single (some T[k.1]) (fun b _ hb0 ↦ by split_ifs <;>
        [rfl; rw [canonicalTourXPos_eq_zero_iff.mpr fun ⟨_, _, hb⟩ ↦ hb0 hb, mul_zero]])
        (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
    simp only [tourNodes_getElem_ne_some_getElem hnd hk, ↓reduceIte]
    rw [canonicalTourXPos_eq_one_iff.mpr ⟨hk, rfl, rfl⟩, mul_one]
  · simp only [hk, ↓reduceDIte]
    exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
      split_ifs <;> simp [canonicalTourXPos_of_length_le a b (Nat.le_of_not_lt hk)]

/-- Exact evaluation of `rsPrefixSum` on `canonicalTourXPos T` for a duplicate-free list `T`. -/
theorem rsPrefixSum_canonicalTourXPos {N : Type*} [Fintype N]
    (d : Option N → Option N → ℝ) {T : List N} (hnd : T.Nodup) (K : Fin (Fintype.card N)) :
    rsPrefixSum d (canonicalTourXPos T) K = tourPrefixDist d T (min (K.1 + 1) T.length) := by
  rw [rsPrefixSum_eq_sum_range]
  have hterm : ∑ r ∈ Finset.range (K.1 + 1), (if hr : r < Fintype.card N then
        ∑ a : Option N, ∑ b : Option N,
          @ite ℝ (a = b) (Classical.propDecidable _) 0 (d a b * canonicalTourXPos T a b ⟨r, hr⟩)
      else 0) = ∑ r ∈ Finset.range (min (K.1 + 1) T.length), if hr : r < T.length then
        d ((Optimization.tourNodes T)[r]'(by simp; omega)) (some T[r]) else 0 := by
    rw [Finset.sum_congr rfl fun r hr ↦ ?_]
    · symm; refine Finset.sum_subset (Finset.range_mono (min_le_left _ _)) fun r hr1 hr2 ↦ ?_
      rw [Finset.mem_range] at hr1 hr2; simp [show ¬ r < T.length by omega]
    · have hrc := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) K.isLt
      simp only [hrc, ↓reduceDIte, sum_canonicalTourXPos_mul hnd d ⟨r, hrc⟩]
  rw [hterm]
  by_cases hT : T.length = 0
  · simp [hT]
  · rw [tourPrefixDist_def]; simp only [show 1 ≤ min (K.1 + 1) T.length by omega,
      min_le_right, and_self, ↓reduceDIte]
    conv_lhs => rw [show min (K.1 + 1) T.length = (min (K.1 + 1) T.length - 1) + 1 by omega,
      Finset.sum_range_succ']
    simp only [show 0 < T.length by omega, ↓reduceDIte, Optimization.tourNodes_getElem_zero]
    rw [add_comm]; refine congrArg (d none (some T[0]) + ·) (Finset.sum_congr rfl fun r hr ↦ ?_)
    have hr_lt : r + 1 < T.length := by rw [Finset.mem_range] at hr; omega
    simp only [hr_lt, ↓reduceDIte]; rw [Optimization.tourNodes_getElem_customer T (by omega)]

/-- Evaluation of `rsPrefixSum d (canonicalTourXPos T) K` when `K.1 < T.length`. -/
theorem rsPrefixSum_canonicalTourXPos_of_lt {N : Type*} [Fintype N]
    (d : Option N → Option N → ℝ) {T : List N} (hnd : T.Nodup)
    {K : Fin (Fintype.card N)} (hK : K.1 < T.length) :
    rsPrefixSum d (canonicalTourXPos T) K = tourPrefixDist d T (K.1 + 1) := by
  rw [rsPrefixSum_canonicalTourXPos d hnd K, min_eq_left (by omega)]

/-- Evaluation of `rsPrefixSum d (canonicalTourXPos T) K` when `T.length ≤ K.1`. -/
theorem rsPrefixSum_canonicalTourXPos_of_le {N : Type*} [Fintype N]
    (d : Option N → Option N → ℝ) {T : List N} (hnd : T.Nodup)
    {K : Fin (Fintype.card N)} (hK : T.length ≤ K.1) :
    rsPrefixSum d (canonicalTourXPos T) K = tourPrefixDist d T T.length := by
  rw [rsPrefixSum_canonicalTourXPos d hnd K, min_eq_right (by omega)]

/-- Exact evaluation of `rsReturnSum` on `canonicalTourXPos T` for a duplicate-free list `T`. -/
theorem rsReturnSum_canonicalTourXPos {N : Type*} [Fintype N]
    (dBar : Option N → Option N → ℝ) {T : List N} (hnd : T.Nodup) (K : Fin (Fintype.card N)) :
    rsReturnSum dBar (canonicalTourXPos T) K =
      if hK : K.1 < T.length then dBar (some T[K.1]) none else 0 := by
  rw [rsReturnSum_def]; exact sum_canonicalTourXPos_mul hnd (fun _ b ↦ dBar b none) K

private lemma rsPrefix_add_return_canonical {N : Type*} [Fintype N]
    (d dBar : Option N → Option N → ℝ) {T : List N} (hnd : T.Nodup)
    {K : Fin (Fintype.card N)} (hK : K.1 < T.length) :
    rsPrefixSum d (canonicalTourXPos T) K + rsReturnSum dBar (canonicalTourXPos T) K =
      tourPrefixReturnLength d dBar T (K.1 + 1) := by
  rw [rsPrefixSum_canonicalTourXPos_of_lt d hnd hK, rsReturnSum_canonicalTourXPos dBar hnd K,
    tourPrefixReturnLength_eq_add d dBar (by omega) hK]
  simp only [hK, ↓reduceDIte]; rfl

/-- First 1-indexed tour position `k ∈ [1, T.length]` at which `tourPrefixReturnLength d dBar T k`
exceeds `L`, or `T.length + 1` if none. -/
noncomputable def forwardCheckingCutoff {N : Type*} (d dBar : Option N → Option N → ℝ)
    (L : ℝ) (T : List N) : ℕ :=
  @Nat.find (fun k ↦ (1 ≤ k ∧ k ≤ T.length ∧ L < tourPrefixReturnLength d dBar T k) ∨
      k = T.length + 1) (Classical.decPred _) ⟨T.length + 1, Or.inr rfl⟩
lemma forwardCheckingCutoff_def {N : Type*} (d dBar : Option N → Option N → ℝ) (L : ℝ)
    (T : List N) : forwardCheckingCutoff d dBar L T =
      @Nat.find (fun k ↦ (1 ≤ k ∧ k ≤ T.length ∧ L < tourPrefixReturnLength d dBar T k) ∨
          k = T.length + 1) (Classical.decPred _) ⟨T.length + 1, Or.inr rfl⟩ := rfl
private lemma forwardCheckingCutoff_spec {N : Type*} (d dBar : Option N → Option N → ℝ) (L : ℝ)
    (T : List N) : (1 ≤ forwardCheckingCutoff d dBar L T ∧ forwardCheckingCutoff d dBar L T ≤
        T.length ∧ L < tourPrefixReturnLength d dBar T (forwardCheckingCutoff d dBar L T)) ∨
      forwardCheckingCutoff d dBar L T = T.length + 1 :=
  @Nat.find_spec (fun k ↦ (1 ≤ k ∧ k ≤ T.length ∧ L < tourPrefixReturnLength d dBar T k) ∨
      k = T.length + 1) (Classical.decPred _) ⟨T.length + 1, Or.inr rfl⟩
private lemma forwardCheckingCutoff_min' {N : Type*} (d dBar : Option N → Option N → ℝ) (L : ℝ)
    (T : List N) {k : ℕ} (hk : (1 ≤ k ∧ k ≤ T.length ∧ L < tourPrefixReturnLength d dBar T k) ∨
      k = T.length + 1) : forwardCheckingCutoff d dBar L T ≤ k :=
  @Nat.find_min' (fun k ↦ (1 ≤ k ∧ k ≤ T.length ∧ L < tourPrefixReturnLength d dBar T k) ∨
      k = T.length + 1) (Classical.decPred _) ⟨T.length + 1, Or.inr rfl⟩ k hk

/-- The forward-checking cutoff is always at least `1`. -/
theorem one_le_forwardCheckingCutoff {N : Type*} (d dBar : Option N → Option N → ℝ)
    (L : ℝ) (T : List N) : 1 ≤ forwardCheckingCutoff d dBar L T := by
  rcases forwardCheckingCutoff_spec d dBar L T with ⟨hk1, _⟩ | hlast <;> [exact hk1; omega]

/-- The forward-checking cutoff is at most `T.length + 1`. -/
theorem forwardCheckingCutoff_le {N : Type*} (d dBar : Option N → Option N → ℝ)
    (L : ℝ) (T : List N) : forwardCheckingCutoff d dBar L T ≤ T.length + 1 :=
  forwardCheckingCutoff_min' d dBar L T (Or.inr rfl)

/-- Every 1-indexed prefix before `forwardCheckingCutoff d dBar L T` satisfies `≤ L`. -/
theorem tourPrefixReturnLength_le_of_lt_cutoff {N : Type*}
    {d dBar : Option N → Option N → ℝ} {L : ℝ} {T : List N} {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k < forwardCheckingCutoff d dBar L T) : tourPrefixReturnLength d dBar T k ≤ L := by
  have hle : k ≤ T.length := by have := forwardCheckingCutoff_le d dBar L T; omega
  by_contra hlt; push Not at hlt
  have hmin := forwardCheckingCutoff_min' d dBar L T (Or.inl ⟨hk1, hle, hlt⟩); omega

/-- Whenever a violation occurs (`cutoff ≤ T.length`), the cutoff prefix strictly exceeds `L`. -/
theorem lt_tourPrefixReturnLength_cutoff {N : Type*} {d dBar : Option N → Option N → ℝ}
    {L : ℝ} {T : List N} (hc : forwardCheckingCutoff d dBar L T ≤ T.length) :
    L < tourPrefixReturnLength d dBar T (forwardCheckingCutoff d dBar L T) := by
  rcases forwardCheckingCutoff_spec d dBar L T with ⟨_, _, hgt⟩ | hlast <;> [exact hgt; omega]

/-- No-violation characterization of `forwardCheckingCutoff`. -/
theorem forwardCheckingCutoff_eq_succ_iff {N : Type*}
    {d dBar : Option N → Option N → ℝ} {L : ℝ} {T : List N} :
    forwardCheckingCutoff d dBar L T = T.length + 1 ↔
      ∀ k ∈ Finset.Icc 1 T.length, tourPrefixReturnLength d dBar T k ≤ L := by
  refine ⟨fun h k hk ↦ tourPrefixReturnLength_le_of_lt_cutoff (Finset.mem_Icc.mp hk).1
      (by have := (Finset.mem_Icc.mp hk).2; rw [h]; omega), fun h ↦ ?_⟩
  have hle := forwardCheckingCutoff_le d dBar L T; by_contra hne
  have hlt : forwardCheckingCutoff d dBar L T ≤ T.length := by omega
  linarith [lt_tourPrefixReturnLength_cutoff hlt,
    h _ (Finset.mem_Icc.mpr ⟨one_le_forwardCheckingCutoff d dBar L T, hlt⟩)]

/-- Exact characterization of `forwardCheckingCutoff` via the first violating prefix `k`. -/
theorem forwardCheckingCutoff_eq_of_first_violation {N : Type*}
    {d dBar : Option N → Option N → ℝ} {L : ℝ} {T : List N} {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ T.length) (hgt : L < tourPrefixReturnLength d dBar T k)
    (hprev : ∀ j : ℕ, 1 ≤ j → j < k → tourPrefixReturnLength d dBar T j ≤ L) :
    forwardCheckingCutoff d dBar L T = k := by
  have hle := forwardCheckingCutoff_min' d dBar L T (Or.inl ⟨hk1, hk2, hgt⟩); by_contra hne
  have hlt : forwardCheckingCutoff d dBar L T < k := by omega
  linarith [lt_tourPrefixReturnLength_cutoff (hlt.le.trans hk2),
    hprev _ (one_le_forwardCheckingCutoff d dBar L T) hlt]

/-- Increasing arc or return weights can only lower `forwardCheckingCutoff`. -/
theorem forwardCheckingCutoff_antitone_weight {N : Type*}
    {d₁ d₂ dBar₁ dBar₂ : Option N → Option N → ℝ} (hd : ∀ a b : Option N, d₁ a b ≤ d₂ a b)
    (hdBar : ∀ a b : Option N, dBar₁ a b ≤ dBar₂ a b) (L : ℝ) (T : List N) :
    forwardCheckingCutoff d₂ dBar₂ L T ≤ forwardCheckingCutoff d₁ dBar₁ L T := by
  by_cases hc₁ : forwardCheckingCutoff d₁ dBar₁ L T = T.length + 1
  · rw [hc₁]; exact forwardCheckingCutoff_le d₂ dBar₂ L T
  · have hc₁_le : forwardCheckingCutoff d₁ dBar₁ L T ≤ T.length := by
      have := forwardCheckingCutoff_le d₁ dBar₁ L T; omega
    exact forwardCheckingCutoff_min' d₂ dBar₂ L T (Or.inl
      ⟨one_le_forwardCheckingCutoff d₁ dBar₁ L T, hc₁_le, lt_of_lt_of_le
        (lt_tourPrefixReturnLength_cutoff hc₁_le)
        (tourPrefixReturnLength_mono_weight hd hdBar T (forwardCheckingCutoff d₁ dBar₁ L T))⟩)

/-- Forward Checking recourse objective value along a customer list `T`. -/
noncomputable def forwardCheckingRecourse {N : Type*} (s : N → ℝ)
    (d dBar : Option N → Option N → ℝ) (L : ℝ) (T : List N) : ℝ :=
  - ∑ r ∈ Finset.Ico (forwardCheckingCutoff d dBar L T - 1) T.length,
      if hr : r < T.length then s T[r] else 0
lemma forwardCheckingRecourse_def {N : Type*} (s : N → ℝ) (d dBar : Option N → Option N → ℝ)
    (L : ℝ) (T : List N) : forwardCheckingRecourse s d dBar L T =
      - ∑ r ∈ Finset.Ico (forwardCheckingCutoff d dBar L T - 1) T.length,
          if hr : r < T.length then s T[r] else 0 := rfl

/-- When every prefix return length is within `L`, Forward Checking incurs zero score loss. -/
theorem forwardCheckingRecourse_of_no_violation {N : Type*} (s : N → ℝ)
    {d dBar : Option N → Option N → ℝ} {L : ℝ} {T : List N}
    (h : ∀ k ∈ Finset.Icc 1 T.length, tourPrefixReturnLength d dBar T k ≤ L) :
    forwardCheckingRecourse s d dBar L T = 0 := by
  rw [forwardCheckingRecourse_def, forwardCheckingCutoff_eq_succ_iff.mpr h]; simp

/-- Formula for `forwardCheckingRecourse` at a verified first violating prefix `k`. -/
theorem forwardCheckingRecourse_of_cutoff {N : Type*} (s : N → ℝ)
    {d dBar : Option N → Option N → ℝ} {L : ℝ} {T : List N} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ T.length) (hgt : L < tourPrefixReturnLength d dBar T k)
    (hprev : ∀ j : ℕ, 1 ≤ j → j < k → tourPrefixReturnLength d dBar T j ≤ L) :
    forwardCheckingRecourse s d dBar L T =
      - ∑ r ∈ Finset.Ico (k - 1) T.length, if hr : r < T.length then s T[r] else 0 := by
  rw [forwardCheckingRecourse_def, forwardCheckingCutoff_eq_of_first_violation hk1 hk2 hgt hprev]

/-- Weight antitonicity of `forwardCheckingRecourse` under nonnegative node scores `s`. -/
theorem forwardCheckingRecourse_antitone_weight {N : Type*} {s : N → ℝ}
    {d₁ d₂ dBar₁ dBar₂ : Option N → Option N → ℝ} (hs : ∀ i : N, 0 ≤ s i)
    (hd : ∀ a b : Option N, d₁ a b ≤ d₂ a b)
    (hdBar : ∀ a b : Option N, dBar₁ a b ≤ dBar₂ a b) (L : ℝ) (T : List N) :
    forwardCheckingRecourse s d₂ dBar₂ L T ≤ forwardCheckingRecourse s d₁ dBar₁ L T := by
  rw [forwardCheckingRecourse_def, forwardCheckingRecourse_def, neg_le_neg_iff]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left
    (Nat.sub_le_sub_right (forwardCheckingCutoff_antitone_weight hd hdBar L T) 1)) fun r _ _ ↦ ?_
  split_ifs with hr <;> [exact hs T[r]; exact le_rfl]

/-- Canonical binary unreached-position indicator `canonicalSeqZ cutoff k`: `1` iff
`cutoff ≤ k.1 + 1`. -/
def canonicalSeqZ {N : Type*} [Fintype N] (cutoff : ℕ) (k : Fin (Fintype.card N)) : ℝ :=
  if cutoff ≤ k.1 + 1 then 1 else 0
lemma canonicalSeqZ_def {N : Type*} [Fintype N] (cutoff : ℕ) (k : Fin (Fintype.card N)) :
    canonicalSeqZ cutoff k = if cutoff ≤ k.1 + 1 then 1 else 0 := rfl
@[simp, grind =]
lemma canonicalSeqZ_apply {N : Type*} [Fintype N] (cutoff : ℕ) (k : Fin (Fintype.card N)) :
    canonicalSeqZ cutoff k = if cutoff ≤ k.1 + 1 then 1 else 0 := rfl

/-- Every entry of `canonicalSeqZ` is binary. -/
theorem isBinary_canonicalSeqZ {N : Type*} [Fintype N] (cutoff : ℕ) (k : Fin (Fintype.card N)) :
    Optimization.IsBinary (canonicalSeqZ cutoff k) :=
  by rw [canonicalSeqZ_def]; exact Optimization.isBinary_ite _

/-- Canonical binary unreached-customer indicator `canonicalSeqY T cutoff i`: `1` iff customer `i`
occurs at some index `r ≥ cutoff - 1` in `T`. -/
noncomputable def canonicalSeqY {N : Type*} (T : List N) (cutoff : ℕ) (i : N) : ℝ :=
  @ite ℝ (∃ r : ℕ, ∃ _ : r < T.length, cutoff - 1 ≤ r ∧ T[r] = i) (Classical.propDecidable _) 1 0
lemma canonicalSeqY_def {N : Type*} (T : List N) (cutoff : ℕ) (i : N) : canonicalSeqY T cutoff i =
    @ite ℝ (∃ r : ℕ, ∃ _ : r < T.length, cutoff - 1 ≤ r ∧ T[r] = i)
      (Classical.propDecidable _) 1 0 := rfl

/-- Every entry of `canonicalSeqY` is binary. -/
theorem isBinary_canonicalSeqY {N : Type*} (T : List N) (cutoff : ℕ) (i : N) :
    Optimization.IsBinary (canonicalSeqY T cutoff i) :=
  @Optimization.isBinary_ite _ (Classical.propDecidable _)
@[simp, grind =]
lemma canonicalSeqY_eq_one_iff {N : Type*} {T : List N} {cutoff : ℕ} {i : N} :
    canonicalSeqY T cutoff i = 1 ↔ ∃ r : ℕ, ∃ _ : r < T.length, cutoff - 1 ≤ r ∧ T[r] = i := by
  rw [canonicalSeqY_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ by norm_num at h01, fun hex ↦ (h hex).elim⟩
@[simp, grind =]
lemma canonicalSeqY_eq_zero_iff {N : Type*} {T : List N} {cutoff : ℕ} {i : N} :
    canonicalSeqY T cutoff i = 0 ↔ ¬ ∃ r : ℕ, ∃ _ : r < T.length, cutoff - 1 ≤ r ∧ T[r] = i := by
  rw [canonicalSeqY_def]; split_ifs with h
  · exact ⟨fun h10 ↦ by norm_num at h10, fun hnex ↦ (hnex h).elim⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- Exact evaluation of `rsObj s (canonicalSeqY T cutoff)` for a duplicate-free list `T`. -/
theorem rsObj_canonicalSeqY {N : Type*} [Fintype N] (s : N → ℝ) {T : List N} (hnd : T.Nodup)
    (cutoff : ℕ) : rsObj s (canonicalSeqY T cutoff) =
      - ∑ r ∈ Finset.Ico (cutoff - 1) T.length, if hr : r < T.length then s T[r] else 0 := by
  classical
  rw [rsObj_def]; congr 1
  have hlhs : ∑ i : N, s i * canonicalSeqY T cutoff i = ∑ i ∈ Finset.univ.filter
      (fun i : N ↦ ∃ r : ℕ, ∃ _ : r < T.length, cutoff - 1 ≤ r ∧ T[r] = i), s i := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi <;> [rw [canonicalSeqY_eq_one_iff.mpr hi, mul_one];
      rw [canonicalSeqY_eq_zero_iff.mpr hi, mul_zero]]
  rw [hlhs]; symm
  refine Finset.sum_bij (fun r hr ↦ T[r]'(Finset.mem_Ico.mp hr).2) ?_
    (fun _ _ _ _ heq ↦ (List.Nodup.getElem_inj_iff hnd).mp heq) ?_
    (fun r hr ↦ by simp [(Finset.mem_Ico.mp hr).2])
  · intro r hr; obtain ⟨hr1, hr2⟩ := Finset.mem_Ico.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, hr2, hr1, rfl⟩⟩
  · intro i hi; obtain ⟨r, hr2, hr1, rfl⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨r, Finset.mem_Ico.mpr ⟨hr1, hr2⟩, rfl⟩

/-- Whenever `0 ≤ dBar (some (T.getLast hne)) none`, the big-`M` prefix-return bound implies
`tourPrefixDist d T T.length ≤ L + M`. -/
theorem tourPrefixDist_le_add_of_bigM {N : Type*} {d dBar : Option N → Option N → ℝ}
    {L M : ℝ} {T : List N} (hne : T ≠ []) (hdBar_last : 0 ≤ dBar (some (T.getLast hne)) none)
    (hM : ∀ k : ℕ, 1 ≤ k → k ≤ T.length → tourPrefixReturnLength d dBar T k ≤ L + M) :
    tourPrefixDist d T T.length ≤ L + M := by
  have hlen : 1 ≤ T.length := List.length_pos_of_ne_nil hne
  have hret := hM T.length hlen le_rfl
  rw [tourPrefixReturnLength_eq_add d dBar hlen le_rfl] at hret
  have hdBar' : 0 ≤ dBar (some (T[T.length - 1]'(by omega))) none := by
    rwa [← List.getLast_eq_getElem hne]
  linarith

/-- Feasibility of the canonical Forward Checking assignment for `Optimization.tourArcFlow T`. -/
theorem isRSFeasible_canonical {N : Type*} [Fintype N]
    {dBar d : Option N → Option N → ℝ} {L M : ℝ} {T : List N}
    (hne : T ≠ []) (hnd : T.Nodup) (hdBar : ∀ a : Option N, 0 ≤ dBar a none)
    (hM : ∀ k : ℕ, 1 ≤ k → k ≤ T.length → tourPrefixReturnLength d dBar T k ≤ L + M) :
    let cutoff := forwardCheckingCutoff d dBar L T
    IsRSFeasible dBar d L M (Optimization.tourArcFlow T)
      (canonicalTourXPos T) (canonicalSeqY T cutoff) (canonicalSeqZ cutoff) := by
  classical
  intro cutoff
  refine ⟨fun j h ↦ ?_, fun i j k ↦ ?_, fun K ↦ ?_, fun k hk ↦ ?_, fun j k ↦ ?_,
    isBinary_canonicalTourXPos T, isBinary_canonicalSeqY T cutoff, isBinary_canonicalSeqZ cutoff⟩
  · rcases Optimization.isBinary_tourArcFlow T none (some j) with h0 | h1
    · rw [h0]; exact (isBinary_canonicalTourXPos T none (some j) ⟨0, h⟩).nonneg
    · have harc := Optimization.tourArcFlow_eq_one_iff.mp h1
      rw [Optimization.isTourArc_none_left_iff_of_ne_nil hne, List.head_eq_getElem_zero] at harc
      rw [h1, canonicalTourXPos_eq_one_iff.mpr ⟨List.length_pos_of_ne_nil hne,
        (Optimization.tourNodes_getElem_zero T).symm, Option.some.inj harc ▸ rfl⟩]
  · have hprev_le : prevXPosSum (canonicalTourXPos T) i k ≤ 1 := by
      rw [prevXPosSum_def]; split_ifs
      · exact sum_canonicalTourXPos_in_le_one T i ⟨k.1 - 1, by omega⟩
      · exact zero_le_one
    rcases Optimization.isBinary_tourArcFlow T (some i) (some j) with h0 | h1
    · rw [h0]; linarith [(isBinary_canonicalTourXPos T (some i) (some j) k).nonneg]
    · obtain ⟨r, hr, hi, hj⟩ :=
        Optimization.isTourArc_some_some_iff_getElem.mp (Optimization.tourArcFlow_eq_one_iff.mp h1)
      by_cases hk0 : k.1 = 0
      · rw [h1, show prevXPosSum (canonicalTourXPos T) i k = 0 by rw [prevXPosSum_def]; simp [hk0]]
        linarith [(isBinary_canonicalTourXPos T (some i) (some j) k).nonneg]
      · by_cases hkr : k.1 - 1 = r
        · have hk_eq : k.1 = r + 1 := by omega
          have ha_eq : some i = (Optimization.tourNodes T)[k.1]'(by simp; omega) := by
            have hc := Optimization.tourNodes_getElem_customer T (by omega : r < T.length)
            rw [← hi]; simpa [hk_eq] using hc.symm
          rw [h1, canonicalTourXPos_eq_one_iff.mpr ⟨by omega, ha_eq,
            by rw [← hj]; congr 2; exact hk_eq.symm⟩]; linarith
        · have hprev0 : prevXPosSum (canonicalTourXPos T) i k = 0 := by
            rw [prevXPosSum_of_pos _ i (Nat.pos_of_ne_zero hk0)]
            exact Finset.sum_eq_zero fun l _ ↦ canonicalTourXPos_eq_zero_iff.mpr fun ⟨_, _, hb⟩ ↦
              hkr ((List.Nodup.getElem_inj_iff hnd).mp ((Option.some.inj hb).symm.trans hi.symm))
          rw [h1, hprev0]; linarith [(isBinary_canonicalTourXPos T (some i) (some j) k).nonneg]
  · by_cases hK : K.1 < T.length
    · rw [rsPrefix_add_return_canonical d dBar hnd hK, canonicalSeqZ_apply]; split_ifs with hc
      · simpa using hM (K.1 + 1) (by omega) hK
      · simp only [mul_zero, add_zero]
        exact tourPrefixReturnLength_le_of_lt_cutoff (by omega) (lt_of_not_ge hc)
    · have hcut_le : cutoff ≤ K.1 + 1 :=
        (forwardCheckingCutoff_le d dBar L T).trans (Nat.add_le_add_right (Nat.le_of_not_lt hK) 1)
      rw [rsPrefixSum_canonicalTourXPos_of_le d hnd (Nat.le_of_not_lt hK),
        rsReturnSum_canonicalTourXPos dBar hnd K,
        show canonicalSeqZ cutoff K = 1 by simp [canonicalSeqZ_apply, hcut_le], mul_one]
      simp only [hK, ↓reduceDIte, add_zero]
      exact tourPrefixDist_le_add_of_bigM hne (hdBar (some (T.getLast hne))) hM
  · simp only [canonicalSeqZ_apply]; split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  · have hsum_le := sum_canonicalTourXPos_in_le_one T j k
    have hy0 := (isBinary_canonicalSeqY T cutoff j).nonneg
    have hz1 := (isBinary_canonicalSeqZ cutoff k).le_one
    by_cases hk : k.1 < T.length
    · by_cases htj : T[k.1] = j
      · by_cases hc : cutoff ≤ k.1 + 1
        · rw [show canonicalSeqZ cutoff k = 1 by simp [hc],
            canonicalSeqY_eq_one_iff.mpr ⟨k.1, hk, by omega, htj⟩]; linarith
        · rw [show canonicalSeqZ cutoff k = 0 by simp [hc]]; linarith
      · rw [Finset.sum_eq_zero fun i _ ↦ canonicalTourXPos_eq_zero_iff.mpr fun ⟨_, _, hb⟩ ↦
          htj (Option.some.inj hb).symm]; linarith
    · rw [Finset.sum_eq_zero fun i _ ↦ canonicalTourXPos_of_length_le i (some j) (by omega)]
      linarith

/-- Optimality of the canonical Forward Checking assignment in `Recourse-Sequential`. -/
theorem isRSOptimal_canonical {N : Type*} [Fintype N] {s : N → ℝ}
    {dBar d : Option N → Option N → ℝ} {L M : ℝ} {T : List N}
    (hne : T ≠ []) (hnd : T.Nodup) (hd : ∀ a b : Option N, 0 ≤ d a b)
    (hdBar : ∀ a : Option N, 0 ≤ dBar a none) (hs : ∀ i : N, 0 ≤ s i)
    (hM : ∀ k : ℕ, 1 ≤ k → k ≤ T.length → tourPrefixReturnLength d dBar T k ≤ L + M) :
    let cutoff := forwardCheckingCutoff d dBar L T
    IsRSOptimal s dBar d L M (Optimization.tourArcFlow T)
      (canonicalTourXPos T) (canonicalSeqY T cutoff) (canonicalSeqZ cutoff) := by
  intro cutoff
  refine ⟨isRSFeasible_canonical hne hnd hdBar hM, fun xPos' y' z' hfeas' ↦
    rsObj_antitone hs fun i ↦ ?_⟩
  by_cases hy : canonicalSeqY T cutoff i = 1
  · obtain ⟨r, hr, hrcut, htri⟩ := canonicalSeqY_eq_one_iff.mp hy
    have hc1 := one_le_forwardCheckingCutoff d dBar L T
    have hc_le : cutoff ≤ T.length := by omega
    have hcard := hnd.length_le_card
    let K₀ : Fin (Fintype.card N) := ⟨cutoff - 1, by omega⟩
    let kr : Fin (Fintype.card N) := ⟨r, by omega⟩
    have hK₀_lt : K₀.1 < T.length := by change cutoff - 1 < T.length; omega
    have hret_gt := lt_tourPrefixReturnLength_cutoff hc_le
    have hret_eq : tourPrefixReturnLength d dBar T cutoff =
        rsPrefixSum d (canonicalTourXPos T) K₀ + rsReturnSum dBar (canonicalTourXPos T) K₀ := by
      rw [rsPrefix_add_return_canonical d dBar hnd hK₀_lt,
        show K₀.1 + 1 = cutoff from Nat.sub_add_cancel hc1]
    have hle_sum : rsPrefixSum d (canonicalTourXPos T) K₀ +
        rsReturnSum dBar (canonicalTourXPos T) K₀ ≤ rsPrefixSum d xPos' K₀ +
          rsReturnSum dBar xPos' K₀ := add_le_add
      (rsPrefixSum_mono_xPos (fun a b _ ↦ hd a b) (canonicalTourXPos_le_xPos hfeas') K₀)
      (rsReturnSum_mono_xPos hdBar (canonicalTourXPos_le_xPos hfeas') K₀)
    have hzK₀ : z' K₀ = 1 := (hfeas'.z_bin K₀).eq_one_of_ne_zero fun hz0 ↦ by
      have hbd := hfeas'.length_bound K₀; rw [hz0, mul_zero, add_zero] at hbd; linarith
    have hzkr : z' kr = 1 := le_antisymm (hfeas'.z_bin kr).le_one (hzK₀ ▸ hfeas'.z_mono_le hrcut)
    have hcan_r : canonicalTourXPos T ((Optimization.tourNodes T)[r]'(by simp; omega))
        (some i) kr = 1 := canonicalTourXPos_eq_one_iff.mpr ⟨hr, rfl, congrArg some htri.symm⟩
    have hx_r : xPos' ((Optimization.tourNodes T)[r]'(by simp; omega)) (some i) kr = 1 :=
      le_antisymm (hfeas'.xPos_bin _ _ _).le_one (hcan_r ▸ canonicalTourXPos_le_xPos hfeas' _ _ kr)
    have hsum_ge : 1 ≤ ∑ a : Option N, xPos' a (some i) kr :=
      hx_r ▸ Finset.single_le_sum (fun a _ ↦ (hfeas'.xPos_bin a (some i) kr).nonneg)
        (Finset.mem_univ ((Optimization.tourNodes T)[r]'(by simp; omega)))
    rw [hy, le_antisymm (hfeas'.y_bin i).le_one (by linarith [hfeas'.y_reach i kr])]
  · rw [(isBinary_canonicalSeqY T cutoff i).eq_zero_of_ne_one hy]; exact (hfeas'.y_bin i).nonneg

/-- Exact equivalence between `rsValue` and `forwardCheckingRecourse` along any nonempty
duplicate-free customer tour `T` under nonnegative weights and scores and sufficient big-`M`. -/
theorem rsValue_eq_forwardCheckingRecourse {N : Type*} [Fintype N] {s : N → ℝ}
    {dBar d : Option N → Option N → ℝ} {L M : ℝ} {T : List N} (hne : T ≠ []) (hnd : T.Nodup)
    (hd : ∀ a b : Option N, 0 ≤ d a b) (hdBar : ∀ a : Option N, 0 ≤ dBar a none)
    (hs : ∀ i : N, 0 ≤ s i)
    (hM : ∀ k : ℕ, 1 ≤ k → k ≤ T.length → tourPrefixReturnLength d dBar T k ≤ L + M) :
    rsValue s dBar d L M (Optimization.tourArcFlow T) = forwardCheckingRecourse s d dBar L T := by
  have hopt := isRSOptimal_canonical (s := s) hne hnd hd hdBar hs hM
  rw [← hopt.rsObj_eq_rsValue, rsObj_canonicalSeqY s hnd, forwardCheckingRecourse_def]

/-- Weight antitonicity of `rsValue s dBar d L M (Optimization.tourArcFlow T)` along a tour `T`.
-/
theorem rsValue_tourArcFlow_antitone_weight {N : Type*} [Fintype N] (s : N → ℝ)
    {dBar₁ dBar₂ d₁ d₂ : Option N → Option N → ℝ} {L M : ℝ} {T : List N} (hne : T ≠ [])
    (hnd : T.Nodup) (hd : ∀ a b : Option N, d₁ a b ≤ d₂ a b)
    (hdBar_le : ∀ a : Option N, dBar₁ a none ≤ dBar₂ a none)
    (hdBar₂ : ∀ a : Option N, 0 ≤ dBar₂ a none)
    (hM : ∀ k : ℕ, 1 ≤ k → k ≤ T.length → tourPrefixReturnLength d₂ dBar₂ T k ≤ L + M) :
    rsValue s dBar₂ d₂ L M (Optimization.tourArcFlow T) ≤
      rsValue s dBar₁ d₁ L M (Optimization.tourArcFlow T) :=
  rsValue_antitone_weight s hd hdBar_le
    ⟨canonicalTourXPos T, canonicalSeqY T (forwardCheckingCutoff d₂ dBar₂ L T),
      canonicalSeqZ (forwardCheckingCutoff d₂ dBar₂ L T),
      isRSFeasible_canonical hne hnd hdBar₂ hM⟩

end ForwardChecking

/-! ### Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

/-- Concrete partial-recourse witness on `Fin 2` (`3–4–5` triangle, `L = 12`, `M = 10`,
`d = upperExtremeWeight dBar dHat (1 / 2)`, `T = [0, 1]`): visits node `0` (`6.3 ≤ 12`), aborts
before node `1` (`12.7 > 12`), and attains `rsValue = forwardCheckingRecourse = -20`. -/
theorem exists_rsValue_eq_forwardChecking_fin2 :
    ∃ (pos : Option (Fin 2) → EuclideanSpace ℝ (Fin 2)) (s : Fin 2 → ℝ)
      (dHat : Option (Fin 2) → Option (Fin 2) → ℝ), let dBar := euclideanWeights pos
      let d := upperExtremeWeight dBar dHat (1 / 2); let T : List (Fin 2) := [0, 1]
      d ∈ boxUncertaintySet dBar dHat (1 / 2) ∧ IsFirstStageFeasible dBar dHat 12
        (Optimization.tourArcFlow T) (Optimization.tourOrderPotential T) ∧
        forwardCheckingCutoff d dBar 12 T = 2 ∧ forwardCheckingRecourse s d dBar 12 T = -20 ∧
        IsRSOptimal s dBar d 12 10 (Optimization.tourArcFlow T) (canonicalTourXPos T)
          (canonicalSeqY T 2) (canonicalSeqZ 2) ∧
        rsValue s dBar d 12 10 (Optimization.tourArcFlow T) = -20 ∧
        canonicalSeqY T 2 0 = 0 ∧ canonicalSeqY T 2 1 = 1 ∧
        canonicalSeqZ (N := Fin 2) 2 0 = 0 ∧ canonicalSeqZ (N := Fin 2) 2 1 = 1 := by
  let pos : Option (Fin 2) → EuclideanSpace ℝ (Fin 2)
    | none => WithLp.toLp 2 ![0, 0] | some 0 => WithLp.toLp 2 ![3, 0]
    | some 1 => WithLp.toLp 2 ![3, 4]
  let s : Fin 2 → ℝ := ![10, 20]; let dBar := euclideanWeights pos
  let dHat : Option (Fin 2) → Option (Fin 2) → ℝ := fun a b ↦ (1 / 5 : ℝ) * dBar a b
  let d := upperExtremeWeight dBar dHat (1 / 2); let T : List (Fin 2) := [0, 1]
  have hTne : T ≠ [] := List.cons_ne_nil _ _; have hTnd : T.Nodup := by decide
  have hd_none_0 : dBar none (some 0) = 3 :=
    euclideanWeights_toLp_fin2 rfl rfl (by norm_num) (by norm_num)
  have hd_0_none : dBar (some 0) none = 3 := by
    simpa [dBar, euclideanWeights_apply, dist_comm] using hd_none_0
  have hd_0_1 : dBar (some 0) (some 1) = 4 :=
    euclideanWeights_toLp_fin2 rfl rfl (by norm_num) (by norm_num)
  have hd_1_none : dBar (some 1) none = 5 :=
    euclideanWeights_toLp_fin2 rfl rfl (by norm_num) (by norm_num)
  have hret1 : tourPrefixReturnLength d dBar T 1 = 63 / 10 := by
    rw [tourPrefixReturnLength_one d dBar (by decide)]
    simp only [d, upperExtremeWeight_apply, dHat, T, List.getElem_cons_zero]
    rw [hd_none_0, hd_0_none]; norm_num
  have hret2 : tourPrefixReturnLength d dBar T 2 = 127 / 10 := by
    rw [tourPrefixReturnLength_succ d dBar le_rfl (by decide), tourPrefixDist_one d (by decide)]
    simp only [d, upperExtremeWeight_apply, dHat, T, Nat.sub_self, List.getElem_cons_zero,
      List.getElem_cons_succ]; rw [hd_none_0, hd_0_1, hd_1_none]; norm_num
  have hprev1 : ∀ j : ℕ, 1 ≤ j → j < 2 → tourPrefixReturnLength d dBar T j ≤ 12 := by
    intro j hj1 hj2; obtain rfl : j = 1 := (by omega)
    rw [hret1]; norm_num
  have hcut : forwardCheckingCutoff d dBar 12 T = 2 := forwardCheckingCutoff_eq_of_first_violation
    (by decide) (by decide) (by rw [hret2]; norm_num) hprev1
  have hrec : forwardCheckingRecourse s d dBar 12 T = -20 := by
    rw [forwardCheckingRecourse_of_cutoff s (by decide) (by decide)
      (by rw [hret2]; norm_num) hprev1]; simp [T, s]
  have hd_nn : ∀ a b : Option (Fin 2), 0 ≤ d a b := fun a b ↦ by
    simp only [d, upperExtremeWeight_apply, dHat]; linarith [euclideanWeights_nonneg pos a b]
  have hdB_nn : ∀ a : Option (Fin 2), 0 ≤ dBar a none := fun a ↦ euclideanWeights_nonneg pos a none
  have hs_nn : ∀ i : Fin 2, 0 ≤ s i := fun i ↦ by fin_cases i <;> norm_num [s]
  have hM : ∀ k : ℕ, 1 ≤ k → k ≤ T.length → tourPrefixReturnLength d dBar T k ≤ 12 + 10 := by
    intro k hk1 hk2; rcases show k = 1 ∨ k = 2 by simp [T] at hk2; omega with rfl | rfl <;>
      [rw [hret1]; rw [hret2]] <;> norm_num
  have hfirst : IsFirstStageFeasible dBar dHat 12 (Optimization.tourArcFlow T)
      (Optimization.tourOrderPotential T) := by
    refine ⟨Optimization.isMTZTourFlow_tourArcFlow_tourOrderPotential hTne hTnd, ?_⟩
    rw [tourArcWeightSum_tourArcFlow hTne hTnd, show T.length - 1 = 1 from rfl,
      Finset.sum_range_one]
    have hlt1 : 0 + 1 < T.length := by decide
    simp only [T, List.head_cons, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
      hlt1, ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ, dHat]
    rw [hd_none_0, hd_0_1, hd_1_none]; norm_num
  have hopt := isRSOptimal_canonical (s := s) hTne hTnd hd_nn hdB_nn hs_nn hM
  have hval := rsValue_eq_forwardCheckingRecourse (s := s) hTne hTnd hd_nn hdB_nn hs_nn hM
  refine ⟨pos, s, dHat, upperExtremeWeight_mem_boxUncertaintySet dBar dHat (by norm_num),
    hfirst, hcut, hrec, ?_, by rw [hval, hrec], ?_,
    canonicalSeqY_eq_one_iff.mpr ⟨1, by decide, le_rfl, rfl⟩,
    by simp [canonicalSeqZ_apply], by simp [canonicalSeqZ_apply]⟩
  · dsimp only at hopt ⊢; rw [hcut] at hopt; exact hopt
  · rw [canonicalSeqY_eq_zero_iff]; rintro ⟨r, hr, hr1, hr0⟩
    have hr_eq : r = 1 := by simp at hr; omega
    subst hr_eq; simp at hr0

end Witness

end Papers.arxiv_1701_00090.Orienteering
