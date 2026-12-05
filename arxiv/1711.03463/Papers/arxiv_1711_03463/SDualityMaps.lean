/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import «Papers».arxiv_1711_03463.XYBijections

/-!
# $S$-Duality Maps for Rigid Surface Operators ($WB$, $WC$, $WCC$, $CB_{eo}$)

This module formalizes Section 3.3 (Eqs. (3.25)–(3.29) and Fig. 13) of Chuanzhong Li and Bao Shou,
*Rigid Surface Operator and Symbol Invariant of Partitions* (`arXiv:1711.03463v3`):

- **`WB`** (Eq. (3.25)) mapping rigid unipotent $B_n$ partitions to rigid semisimple $C_n$ surface
  operators $(X_S\lambda_{\mathrm{odd}};\, \lambda_{\mathrm{even}})_C$, preserving symbol and
  illustrated by the rank-16 **Example Eq. (3.26)** (`[13, 10, 6, 3, 1] ↦ ([12, 4], [10, 6])`).
- **`WC`** (Eq. (3.27)) mapping rigid unipotent $C_n$ partitions to rigid semisimple $B_n$ surface
  operators $(X_S^{-1}\lambda_{\mathrm{even}};\, Y_S\lambda_{\mathrm{odd}})_B$, preserving
  rigidity and symbol.
- **`WCC`** (Eq. (3.28), Fig. 13) mapping diagonal rigid semisimple $C_{2k}$ surface operators
  $(\rho; \rho)_C$ to rigid semisimple $B_{2k}$ surface operators
  $(\rho_{\mathrm{even}} + X_S^{-1}\rho_{\mathrm{even}};\,
    \rho_{\mathrm{odd}} + Y_S\rho_{\mathrm{odd}})_B$, proving both full rigidity (via
  interleaved conjugate rows) and symbol preservation.
- **`CB_{eo}`** (Eq. (3.29)) and its exact inverse `mapCBeoInv` between
  $(\lambda_{\mathrm{even}}; \rho_{\mathrm{odd}})_C$ and
  $(\lambda'_{\mathrm{odd}}; \rho'_{\mathrm{even}})_B$, preserving rigidity and symbol.

## Main declarations

- `Papers.arxiv_1711_03463.mapWB`, `Papers.arxiv_1711_03463.mapWB_symbol_equiv`,
  `Papers.arxiv_1711_03463.example_rank16`
- `Papers.arxiv_1711_03463.mapWC`, `Papers.arxiv_1711_03463.mapWC_symbol_equiv`
- `Papers.arxiv_1711_03463.wccDRows`, `Papers.arxiv_1711_03463.wccBRows`,
  `Papers.arxiv_1711_03463.wccDRows_perm`, `Papers.arxiv_1711_03463.wccBRows_perm`,
  `Papers.arxiv_1711_03463.conjRows_partwiseAdd_eq_of_perm`,
  `Papers.arxiv_1711_03463.mapWCC`, `Papers.arxiv_1711_03463.mapWCC_eq_partwiseAdd`,
  `Papers.arxiv_1711_03463.mapWCC_symbol_equiv`
- `Papers.arxiv_1711_03463.mapCBeo`, `Papers.arxiv_1711_03463.mapCBeoInv`,
  `Papers.arxiv_1711_03463.mapCBeo_symbol_equiv`,
  `Papers.arxiv_1711_03463.mapCBeoInv_mapCBeo`

## Source correspondence

- `arXiv:1711.03463v3` (`Rigid_surface_operators_and_Symbol_Invariant_of_Partitions.tex`):
  - Section 3.3 (Eqs. (3.25)–(3.29), Fig. 13, L854–940) ↔ `mapWB`, `example_rank16`, `mapWC`,
    `mapWCC`, `mapWCC_eq_partwiseAdd`, `mapCBeo`
  - Section 4.5 ($EO$ inverse of $CB_{eo}$, L1282–1285) ↔ `mapCBeoInv`
-/

public section

open Nat.Partition

namespace Papers.arxiv_1711_03463

/-! ### 1. Partition constructors from rigid all-even / all-odd row lists -/

lemma isRigidTypeC_of_isRigidEvenRowsC {k : ℕ} {rows : List ℕ}
    (h : IsRigidEvenRowsC rows) (hsum : rows.sum = 2 * k) :
    (ofConjRows rows hsum).IsRigidTypeC :=
  isRigidTypeC_ofConjRows rows (fun s hs ↦ (h.2.1 s hs).1) hsum h.1
    (fun j ↦ by
      have hmod : ∀ i, rows.getD i 0 % 2 = 0 := fun i ↦ by
        by_cases hi : i < rows.length
        · rw [List.getD_eq_getElem _ _ hi]
          obtain ⟨m, hm⟩ := (h.2.1 _ (List.getElem_mem hi)).2; omega
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
      rw [hmod, hmod])
    h.2.2

lemma isRigidTypeD_of_isRigidEvenRowsD {k : ℕ} {rows : List ℕ}
    (h : IsRigidEvenRowsD rows) (hsum : rows.sum = 2 * k) :
    IsRigidTypeD (ofConjRows rows hsum) :=
  isRigidTypeD_ofConjRows rows (fun s hs ↦ (h.2.1 s hs).1) hsum h.1
    (by
      by_cases hi : 0 < rows.length
      · rw [List.getD_eq_getElem _ _ hi]; exact (h.2.1 _ (List.getElem_mem hi)).2
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; exact ⟨0, rfl⟩)
    (fun j ↦ by
      have hmod : ∀ i, rows.getD i 0 % 2 = 0 := fun i ↦ by
        by_cases hi : i < rows.length
        · rw [List.getD_eq_getElem _ _ hi]
          obtain ⟨m, hm⟩ := (h.2.1 _ (List.getElem_mem hi)).2; omega
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
      rw [hmod, hmod])
    h.2.2

lemma isRigidTypeB_of_isRigidOddRowsB {k : ℕ} {rows : List ℕ}
    (h : IsRigidOddRowsB rows) (hsum : rows.sum = 2 * k + 1) :
    (ofConjRows rows hsum).IsRigidTypeB := by
  have hpos : ∀ s ∈ rows, 0 < s := fun s hs ↦ by obtain ⟨m, rfl⟩ := h.2.1 s hs; omega
  have hlen_odd : Odd rows.length := h.2.2.1
  have hlen_pos : 0 < rows.length := by obtain ⟨m, hm⟩ := hlen_odd; omega
  exact isRigidTypeB_ofConjRows rows hpos hsum h.1
    (by rw [List.getD_eq_getElem _ _ hlen_pos]; exact h.2.1 _ (List.getElem_mem hlen_pos))
    (fun j ↦ by
      by_cases h1 : 2 * j + 1 < rows.length
      · have h2 : 2 * j + 2 < rows.length := by obtain ⟨m, hm⟩ := hlen_odd; omega
        rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
        obtain ⟨a, ha⟩ := h.2.1 _ (List.getElem_mem h1)
        obtain ⟨b, hb⟩ := h.2.1 _ (List.getElem_mem h2)
        omega
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h1),
            List.getD_eq_default _ _ (by omega)])
    h.2.2.2

/-! ### 2. Map `WB` and rank-16 concrete example -/

/-- Map $WB$: sends a rigid unipotent $B_n$ partition `μ` to the rigid semisimple $C_n$ surface
operator $(X_S\mu_{\mathrm{odd}};\, \mu_{\mathrm{even}})_C$. -/
@[expose] def mapWB {n : ℕ} (μ : (2 * n + 1).Partition) (hr : μ.IsRigidTypeB) :
    RigidSurfaceOpC n :=
  let oddR := oddConjRows (conjRows μ)
  let evR := evenConjRows (conjRows μ)
  have hsp := split_rigidB_rows hr
  have hxs := mapXSRows_spec hsp.1
  have hxs_eq : (mapXSRows oddR).sum + 1 = oddR.sum := hxs.1
  have hsum_split : oddR.sum + evR.sum = 2 * n + 1 :=
    (oddConjRows_sum_add_evenConjRows_sum (conjRows μ)).trans (conjRows_sum μ)
  have hev_sum : Even evR.sum := even_sum_of_allEven (fun s hs ↦ (hsp.2.1.2.1 s hs).2)
  have hxs_sum : Even (mapXSRows oddR).sum :=
    even_sum_of_allEven (fun s hs ↦ (hxs.2.1.2.1 s hs).2)
  let k := (mapXSRows oddR).sum / 2
  have hk1 : (mapXSRows oddR).sum = 2 * k := by obtain ⟨m, hm⟩ := hxs_sum; omega
  have hk2 : evR.sum = 2 * (n - k) := by obtain ⟨m, hm⟩ := hev_sum; omega
  { k := k
    hk := by obtain ⟨m, hm⟩ := hev_sum; omega
    fst := ofConjRows (mapXSRows oddR) hk1
    snd := ofConjRows evR hk2
    fst_rigid := isRigidTypeC_of_isRigidEvenRowsC hxs.2.1 hk1
    snd_rigid := isRigidTypeC_of_isRigidEvenRowsC hsp.2.1 hk2 }

/-- $WB$ preserves the symbol invariant: `(mapWB μ hr).symbol ~ symbolB μ`. -/
theorem mapWB_symbol_equiv {n : ℕ} (μ : (2 * n + 1).Partition) (hr : μ.IsRigidTypeB) :
    (mapWB μ hr).symbol.Equiv (symbolB μ) := by
  have hsp := split_rigidB_rows hr
  have hxs := mapXSRows_spec hsp.1
  have h1 := (mapWB μ hr).symbol_equiv_conjRows
  have hcr1 : conjRows (mapWB μ hr).fst = mapXSRows (oddConjRows (conjRows μ)) :=
    conjRows_ofConjRows_of_pos _ (fun s hs ↦ (hxs.2.1.2.1 s hs).1)
      (sortedGE_of_isChain_gt hxs.2.1.1) _
  have hcr2 : conjRows (mapWB μ hr).snd = evenConjRows (conjRows μ) :=
    conjRows_ofConjRows_of_pos _ (fun s hs ↦ (hsp.2.1.2.1 s hs).1)
      (sortedGE_of_isChain_gt hsp.2.1.1) _
  rw [hcr1, hcr2, hxs.2.2.2, hsp.2.2] at h1
  exact h1.trans (symbolB_equiv_symbolFromConjRows hr.1).symm

/-- Rank-16 concrete evaluation of `mapWB`: for the rigid $B_{16}$ partition
$\lambda = 5\, 4^2\, 3^3\, 2^4\, 1^3$ (conjugate rows `[13, 10, 6, 3, 1]`), `mapWB` produces the
rigid $C_{16}$ surface operator $(2^4\, 1^8;\, 2^6\, 1^4)$ with conjugate rows
`([12, 4], [10, 6])`. -/
theorem example_rank16 :
    ∃ (μ : (2 * 16 + 1).Partition) (hr : μ.IsRigidTypeB),
      conjRows μ = [13, 10, 6, 3, 1] ∧
      conjRows (mapWB μ hr).fst = [12, 4] ∧
      conjRows (mapWB μ hr).snd = [10, 6] := by
  let μ : (2 * 16 + 1).Partition := ofConjRows [13, 10, 6, 3, 1] rfl
  have hcr : conjRows μ = [13, 10, 6, 3, 1] :=
    conjRows_ofConjRows_of_pos [13, 10, 6, 3, 1] (by decide)
      (sortedGE_of_isChain_gt (by decide)) rfl
  have hr : μ.IsRigidTypeB := isRigidTypeB_ofConjRows [13, 10, 6, 3, 1]
    (by decide) rfl (by decide) (by decide)
    (fun j ↦ by
      rcases j with _ | _ | j
      · decide
      · decide
      · rw [List.getD_eq_default _ _ (by dsimp; omega),
            List.getD_eq_default _ _ (by dsimp; omega)])
    (fun j ↦ by
      rcases j with _ | _ | _ | j
      · decide
      · decide
      · decide
      · rw [List.getD_eq_default _ _ (by dsimp; omega),
            List.getD_eq_default _ _ (by dsimp; omega)]
        decide)
  refine ⟨μ, hr, hcr, ?_, ?_⟩
  · have hsp := split_rigidB_rows hr
    have hxs := mapXSRows_spec hsp.1
    have h1 : conjRows (mapWB μ hr).fst = mapXSRows (oddConjRows (conjRows μ)) :=
      conjRows_ofConjRows_of_pos _ (fun s hs ↦ (hxs.2.1.2.1 s hs).1)
        (sortedGE_of_isChain_gt hxs.2.1.1) _
    rw [h1, hcr]; rfl
  · have hsp := split_rigidB_rows hr
    have h2 : conjRows (mapWB μ hr).snd = evenConjRows (conjRows μ) :=
      conjRows_ofConjRows_of_pos _ (fun s hs ↦ (hsp.2.1.2.1 s hs).1)
        (sortedGE_of_isChain_gt hsp.2.1.1) _
    rw [h2, hcr]; rfl

/-! ### 3. Map `WC` -/

/-- Map $WC$: sends a rigid unipotent $C_n$ partition `μ` to the rigid semisimple $B_n$ surface
operator $(X_S^{-1}\mu_{\mathrm{even}};\, Y_S\mu_{\mathrm{odd}})_B$. -/
@[expose] def mapWC {n : ℕ} (μ : (2 * n).Partition) (hr : μ.IsRigidTypeC) :
    RigidSurfaceOpB n :=
  let oddR := oddConjRows (conjRows μ)
  let evR := evenConjRows (conjRows μ)
  have hrc := (isRigidTypeC_iff_conjRows μ).mp hr
  have hsp := split_rigidC_rows (fun s hs ↦ conjRows_pos μ hs) hrc.1
    (fun j ↦ by simpa only [conjRow_def] using hrc.2.1 j)
    (fun j ↦ by simpa only [conjRow_def] using hrc.2.2 j)
  have hxsi := mapXSInvRows_spec hsp.2.1
  have hys := mapYSRows_spec hsp.1
  have hxsi_eq : (mapXSInvRows evR).sum = evR.sum + 1 := hxsi.1
  have hys_eq : (mapYSRows oddR).sum = oddR.sum := hys.1
  have hsum_split : oddR.sum + evR.sum = 2 * n :=
    (oddConjRows_sum_add_evenConjRows_sum (conjRows μ)).trans (conjRows_sum μ)
  have hev_sum : Even evR.sum := even_sum_of_allEven (fun s hs ↦ (hsp.2.1.2.1 s hs).2)
  have hodd_sum : Even oddR.sum := even_sum_of_isRigidOddRowsC hsp.1
  let k := evR.sum / 2
  have hk1 : (mapXSInvRows evR).sum = 2 * k + 1 := by obtain ⟨m, hm⟩ := hev_sum; omega
  have hk2 : (mapYSRows oddR).sum = 2 * (n - k) := by
    obtain ⟨m1, hm1⟩ := hev_sum; obtain ⟨m2, hm2⟩ := hodd_sum; omega
  { k := k
    hk := by obtain ⟨m1, hm1⟩ := hev_sum; obtain ⟨m2, hm2⟩ := hodd_sum; omega
    fst := ofConjRows (mapXSInvRows evR) hk1
    snd := ofConjRows (mapYSRows oddR) hk2
    fst_rigid := isRigidTypeB_of_isRigidOddRowsB hxsi.2.1 hk1
    snd_rigid := isRigidTypeD_of_isRigidEvenRowsD hys.2.1 hk2 }

/-- $WC$ preserves the symbol invariant: `(mapWC μ hr).symbol ~ symbolC μ`. -/
theorem mapWC_symbol_equiv {n : ℕ} (μ : (2 * n).Partition) (hr : μ.IsRigidTypeC) :
    (mapWC μ hr).symbol.Equiv (symbolC μ) := by
  have hrc := (isRigidTypeC_iff_conjRows μ).mp hr
  have hsp := split_rigidC_rows (fun s hs ↦ conjRows_pos μ hs) hrc.1
    (fun j ↦ by simpa only [conjRow_def] using hrc.2.1 j)
    (fun j ↦ by simpa only [conjRow_def] using hrc.2.2 j)
  have hxsi := mapXSInvRows_spec hsp.2.1
  have hys := mapYSRows_spec hsp.1
  have h1 := (mapWC μ hr).symbol_equiv_conjRows
  have hcr1 : conjRows (mapWC μ hr).fst = mapXSInvRows (evenConjRows (conjRows μ)) :=
    conjRows_ofConjRows_of_pos _
      (fun s hs ↦ by obtain ⟨m, rfl⟩ := hxsi.2.1.2.1 s hs; omega)
      (sortedGE_of_isChain_gt hxsi.2.1.1) _
  have hcr2 : conjRows (mapWC μ hr).snd = mapYSRows (oddConjRows (conjRows μ)) :=
    conjRows_ofConjRows_of_pos _ (fun s hs ↦ (hys.2.1.2.1 s hs).1)
      (sortedGE_of_isChain_gt hys.2.1.1) _
  rw [hcr1, hcr2, hxsi.2.2.2, hys.2.2.2, ClassicalSymbol.add_comm, hsp.2.2] at h1
  exact h1.trans (symbolC_equiv_symbolFromConjRows hr.1).symm

/-! ### 4. Interleaved row-sum and Map `WCC` -/

/-- Interleaved conjugate rows implementing $\rho_{\mathrm{odd}} + Y_S \rho_{\mathrm{odd}}$: each
odd pairwise block `[a, b]` of $\rho_{\mathrm{odd}}$ combines with its $Y_S$-image `[a + 1, b - 1]`
to give `[a + 1, a, b, b - 1]` (or `[a + 1, a, 1]` when `b = 1`). -/
@[expose] def wccDRows : List ℕ → List ℕ
  | [] => []
  | [a] => [a + 1, a]
  | [a, b] => if b = 1 then [a + 1, a, 1] else [a + 1, a, b, b - 1]
  | a :: b :: c :: rest => (a + 1) :: a :: b :: (b - 1) :: wccDRows (c :: rest)

/-- Interleaved conjugate rows implementing $\rho_{\mathrm{even}} + X_S^{-1}\rho_{\mathrm{even}}$:
`[] ↦ [1]` and `e₁ :: rest ↦ (e₁ + 1) :: e₁ :: wccDRows (mapYSInvRows rest)`. -/
@[expose] def wccBRows : List ℕ → List ℕ
  | [] => [1]
  | e₁ :: rest => (e₁ + 1) :: e₁ :: wccDRows (mapYSInvRows rest)

private lemma headD_wccDRows_eq (c : ℕ) (u : List ℕ) :
    (wccDRows (c :: u)).headD 0 = c + 1 := by
  cases u with
  | nil => rfl
  | cons d v =>
    cases v with
    | nil => by_cases hd : d = 1 <;> simp [wccDRows, hd]
    | cons e w => rfl

/-- Full specification of `wccDRows` on an all-odd rigid $C_k$ row list `rows`: proves sum,
positivity, strict decrease, rigid $D_{2k}$ parity/gap conditions, and symbol doubling. -/
theorem wccDRows_spec {rows : List ℕ} (h : IsRigidOddRowsC rows) :
    (wccDRows rows).sum = 2 * rows.sum ∧
    (∀ s ∈ wccDRows rows, 0 < s) ∧
    (wccDRows rows).IsChain (· > ·) ∧
    Even ((wccDRows rows).getD 0 0) ∧
    (∀ j : ℕ, (wccDRows rows).getD (2 * j + 1) 0 % 2 = (wccDRows rows).getD (2 * j + 2) 0 % 2) ∧
    (∀ j : ℕ, (wccDRows rows).getD (2 * j) 0 - (wccDRows rows).getD (2 * j + 1) 0 ≠ 2) ∧
    symbolFromConjRows .D (wccDRows rows) =
      symbolFromConjRows .C rows + symbolFromConjRows .C rows := by
  induction rows using List.twoStepInduction with
  | nil =>
    refine ⟨rfl, by simp [wccDRows], by simp [wccDRows], ⟨0, rfl⟩,
      fun j ↦ by simp [wccDRows, List.getD], fun j ↦ by simp [wccDRows, List.getD], rfl⟩
  | singleton a =>
    exfalso; obtain ⟨m, hm⟩ := h.2.2.1; simp at hm; omega
  | cons_cons a b t ih =>
    rcases h with ⟨hch, ho, hlen, hdiff⟩
    have hab : a > b := (List.isChain_cons_cons.mp hch).1
    obtain ⟨ka, rfl⟩ := ho a (by simp)
    obtain ⟨kb, rfl⟩ := ho b (by simp)
    have hkab : ka > kb := by omega
    have hrc0 : rowContribution .D 0 (2 * ka + 1 + 1) = rowContribution .C 0 (2 * ka + 1) := by
      have hp1 : pairRowPositionOf .C 0 = .bottom := rfl
      have hp2 : pairRowPositionOf .D 0 = .top := rfl
      exact ((prop_row_eo (ty₁ := .C) (ty₂ := .D) (i₁ := 0) (i₂ := 0) ⟨ka, rfl⟩).1 hp1 hp2).symm
    have hrc1 : rowContribution .D 1 (2 * ka + 1) = rowContribution .C 0 (2 * ka + 1) :=
      prop_pair_row _ rfl
    have hrc2 : rowContribution .D 2 (2 * kb + 1) = rowContribution .C 1 (2 * kb + 1) :=
      prop_pair_row _ rfl
    have hrc3 : rowContribution .D 3 (2 * kb + 1 - 1) = rowContribution .C 1 (2 * kb + 1) := by
      have hp1 : pairRowPositionOf .C 1 = .top := rfl
      have hp2 : pairRowPositionOf .D 3 = .bottom := rfl
      exact ((prop_row_eo (ty₁ := .C) (ty₂ := .D) (i₁ := 1) (i₂ := 3) ⟨kb, rfl⟩).2 hp1 hp2).symm
    have hadd4 : ∀ x y z w : ClassicalSymbol, (x + y) + (z + w) = (x + z) + (y + w) := by
      intro x y z w
      rw [ClassicalSymbol.add_assoc, ← ClassicalSymbol.add_assoc y z w,
        ClassicalSymbol.add_comm y z, ClassicalSymbol.add_assoc z y w, ← ClassicalSymbol.add_assoc]
    cases t with
    | nil =>
      by_cases hkb : kb = 0
      · subst hkb
        have h1 : 2 * 0 + 1 = 1 := rfl
        simp only [h1, wccDRows, ↓reduceIte, List.sum_cons, List.sum_nil]
        refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl <;> omega
        · simp; omega
        · exact ⟨ka + 1, by simp [List.getD]; omega⟩
        · intro j
          rcases j with _ | j
          · simp [List.getD]
          · rw [List.getD_eq_default _ _ (by dsimp; omega),
                List.getD_eq_default _ _ (by dsimp; omega)]
        · intro j
          rcases j with _ | _ | j
          · simp [List.getD]
          · simp [List.getD]
          · rw [List.getD_eq_default _ _ (by dsimp; omega),
                List.getD_eq_default _ _ (by dsimp; omega)]
            omega
        · change symbolFromConjRowsFrom .D 0 [2 * ka + 1 + 1, 2 * ka + 1, 1] =
            symbolFromConjRowsFrom .C 0 [2 * ka + 1, 1] +
              symbolFromConjRowsFrom .C 0 [2 * ka + 1, 1]
          simp only [symbolFromConjRowsFrom_cons, symbolFromConjRowsFrom_nil,
            ClassicalSymbol.add_zero]
          have h10 : rowContribution .C 1 1 = 0 := by
            rw [rowContribution_eq_pairRowContribution]; rfl
          have hd2 : rowContribution .D 2 1 = 0 := by
            rw [rowContribution_eq_pairRowContribution]; rfl
          rw [h10, hd2, ClassicalSymbol.add_zero, ClassicalSymbol.add_zero, hrc0, hrc1]
      · have hne1 : 2 * kb + 1 ≠ 1 := by omega
        simp only [wccDRows, hne1, ↓reduceIte, List.sum_cons, List.sum_nil]
        refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl <;> omega
        · simp; omega
        · exact ⟨ka + 1, by simp [List.getD]; omega⟩
        · intro j
          rcases j with _ | _ | j
          · simp [List.getD]
          · simp [List.getD]
          · rw [List.getD_eq_default _ _ (by dsimp; omega),
                List.getD_eq_default _ _ (by dsimp; omega)]
        · intro j
          rcases j with _ | _ | j
          · simp [List.getD]
          · simp [List.getD]
          · rw [List.getD_eq_default _ _ (by dsimp; omega),
                List.getD_eq_default _ _ (by dsimp; omega)]
            omega
        · change symbolFromConjRowsFrom .D 0
              [2 * ka + 1 + 1, 2 * ka + 1, 2 * kb + 1, 2 * kb + 1 - 1] =
            symbolFromConjRowsFrom .C 0 [2 * ka + 1, 2 * kb + 1] +
              symbolFromConjRowsFrom .C 0 [2 * ka + 1, 2 * kb + 1]
          simp only [symbolFromConjRowsFrom_cons, symbolFromConjRowsFrom_nil,
            ClassicalSymbol.add_zero]
          rw [hrc0, hrc1, hrc2, hrc3, ← ClassicalSymbol.add_assoc, hadd4]
    | cons c u =>
      have hbc : 2 * kb + 1 > c := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
      have hdiff0 : (2 * kb + 1) - c ≠ 2 := by simpa [List.getD] using hdiff 0
      obtain ⟨kc, rfl⟩ := ho c (by simp)
      have hgap : kb ≥ kc + 2 := by omega
      have ht_rig : IsRigidOddRowsC ((2 * kc + 1) :: u) := by
        refine ⟨(List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).2,
          fun s hs ↦ ho s (by simp [hs]), ?_, fun j ↦ ?_⟩
        · obtain ⟨m, hm⟩ := hlen
          simp only [List.length_cons] at hm ⊢
          exact ⟨m - 1, by omega⟩
        · simpa [List.getD, show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega,
            show 2 * (j + 1) + 2 = 2 * j + 2 + 2 by omega] using hdiff (j + 1)
      obtain ⟨hs_t, hp_t, hc_t, hev_t, hpar_t, hdiff_t, hsym_t⟩ := ih ht_rig
      simp only [wccDRows, List.sum_cons]
      refine ⟨by simp only [List.sum_cons] at hs_t; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro s hs; simp only [List.mem_cons] at hs
        rcases hs with rfl | rfl | rfl | rfl | hs'
        · omega
        · omega
        · omega
        · omega
        · exact hp_t s hs'
      · have hne_t : wccDRows ((2 * kc + 1) :: u) ≠ [] := by
          cases u with
          | nil => simp [wccDRows]
          | cons d v =>
            cases v with
            | nil => by_cases hd : d = 1 <;> simp [wccDRows, hd]
            | cons e w => simp [wccDRows]
        rw [List.isChain_cons_cons, List.isChain_cons_cons, List.isChain_cons_cons]
        refine ⟨by omega, by omega, by omega, ?_⟩
        cases hm : wccDRows ((2 * kc + 1) :: u) with
        | nil => exact absurd hm hne_t
        | cons h1 rest1 =>
          have hh1 : h1 = 2 * kc + 1 + 1 := by
            have := headD_wccDRows_eq (2 * kc + 1) u; rw [hm] at this; simpa using this
          rw [List.isChain_cons_cons]
          exact ⟨by omega, hm ▸ hc_t⟩
      · exact ⟨ka + 1, by simp [List.getD]; omega⟩
      · intro j
        rcases j with _ | _ | j
        · simp [List.getD]
        · have hh : (wccDRows ((2 * kc + 1) :: u)).getD 0 0 = 2 * kc + 1 + 1 := by
            cases u with
            | nil => rfl
            | cons d v =>
              cases v with
              | nil => by_cases hd : d = 1 <;> simp [wccDRows, hd, List.getD]
              | cons e w => rfl
          simp only [List.getD_cons_succ, List.getD_cons_zero]
          rw [hh]; omega
        · simpa [List.getD, show 2 * (j + 2) + 1 = 2 * j + 1 + 4 by omega,
            show 2 * (j + 2) + 2 = 2 * j + 2 + 4 by omega] using hpar_t j
      · intro j
        rcases j with _ | _ | j
        · simp [List.getD]
        · simp [List.getD]
        · simpa [List.getD, show 2 * (j + 2) = 2 * j + 4 by omega,
            show 2 * (j + 2) + 1 = 2 * j + 1 + 4 by omega] using hdiff_t j
      · have hCstep : symbolFromConjRows .C ((2 * ka + 1) :: (2 * kb + 1) :: (2 * kc + 1) :: u) =
            rowContribution .C 0 (2 * ka + 1) +
              (rowContribution .C 1 (2 * kb + 1) + symbolFromConjRows .C ((2 * kc + 1) :: u)) := by
          change symbolFromConjRowsFrom .C 0 ((2 * ka + 1) :: (2 * kb + 1) :: (2 * kc + 1) :: u) = _
          simp only [symbolFromConjRowsFrom_cons, symbolFromConjRowsFrom_add_two]
          rfl
        have hDstep : symbolFromConjRows .D
              ((2 * ka + 1 + 1) :: (2 * ka + 1) :: (2 * kb + 1) :: (2 * kb + 1 - 1) ::
                wccDRows ((2 * kc + 1) :: u)) =
            rowContribution .D 0 (2 * ka + 1 + 1) +
              (rowContribution .D 1 (2 * ka + 1) +
                (rowContribution .D 2 (2 * kb + 1) +
                  (rowContribution .D 3 (2 * kb + 1 - 1) +
                    symbolFromConjRows .D (wccDRows ((2 * kc + 1) :: u))))) := by
          change symbolFromConjRowsFrom .D 0 _ = _
          simp only [symbolFromConjRowsFrom_cons]
          rw [show (0 + 1 + 1 + 1 + 1 : ℕ) = (0 + 2) + 2 by rfl,
            symbolFromConjRowsFrom_add_two, symbolFromConjRowsFrom_add_two]
          rfl
        rw [hDstep, hCstep, hrc0, hrc1, hrc2, hrc3, hsym_t]
        rw [← ClassicalSymbol.add_assoc (rowContribution .C 0 (2 * ka + 1)),
          ← ClassicalSymbol.add_assoc (rowContribution .C 1 (2 * kb + 1)),
          hadd4 (rowContribution .C 1 (2 * kb + 1)),
          hadd4 (rowContribution .C 0 (2 * ka + 1))]

/-- Full specification of `wccBRows` on an all-even rigid $C_k$ row list `rows`: proves sum,
positivity, strict decrease, rigid $B_{2k}$ parity/gap conditions, and symbol doubling. -/
theorem wccBRows_spec {rows : List ℕ} (h : IsRigidEvenRowsC rows) :
    (wccBRows rows).sum = 2 * rows.sum + 1 ∧
    (∀ s ∈ wccBRows rows, 0 < s) ∧
    (wccBRows rows).IsChain (· > ·) ∧
    Odd ((wccBRows rows).getD 0 0) ∧
    (∀ j : ℕ, (wccBRows rows).getD (2 * j + 1) 0 % 2 = (wccBRows rows).getD (2 * j + 2) 0 % 2) ∧
    (∀ j : ℕ, (wccBRows rows).getD (2 * j) 0 - (wccBRows rows).getD (2 * j + 1) 0 ≠ 2) ∧
    symbolFromConjRows .B (wccBRows rows) =
      symbolFromConjRows .C rows + symbolFromConjRows .C rows := by
  cases rows with
  | nil =>
    refine ⟨rfl, fun s hs ↦ by simp [wccBRows] at hs; omega, by simp [wccBRows],
      ⟨0, by simp [wccBRows, List.getD]⟩, fun j ↦ by simp [wccBRows, List.getD],
      fun j ↦ by rcases j with _ | j <;> simp [wccBRows, List.getD], ?_⟩
    change rowContribution .B 0 1 + 0 = 0 + 0
    rw [rowContribution_eq_pairRowContribution]; rfl
  | cons e₁ t =>
    rcases h with ⟨hch, hev, hdiff⟩
    obtain ⟨hp1, ⟨k1, rfl⟩⟩ := hev e₁ (by simp)
    have ht_rig : IsRigidEvenRowsD t :=
      ⟨(List.isChain_cons.mp hch).2, fun s hs ↦ hev s (by simp [hs]),
        fun j ↦ by simpa [List.getD] using hdiff j⟩
    obtain ⟨hsum_ys, hrig_ys, _, hsym_ys⟩ := mapYSInvRows_spec ht_rig
    obtain ⟨hs_d, hp_d, hc_d, hev_d, hpar_d, hdiff_d, hsym_d⟩ := wccDRows_spec hrig_ys
    simp only [wccBRows, List.sum_cons]
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs; simp only [List.mem_cons] at hs
      rcases hs with rfl | rfl | hs'
      · omega
      · omega
      · exact hp_d s hs'
    · rw [List.isChain_cons_cons]
      refine ⟨by omega, ?_⟩
      cases t with
      | nil => simp [wccDRows]
      | cons e₂ u =>
        have h12 : k1 + k1 > e₂ := (List.isChain_cons_cons.mp hch).1
        have hne_ys : mapYSInvRows (e₂ :: u) ≠ [] := by cases u <;> simp
        cases hm : mapYSInvRows (e₂ :: u) with
        | nil => exact absurd hm hne_ys
        | cons h' rest' =>
          have hh' : h' = e₂ - 1 := by
            have := headD_mapYSInvRows_of_ne_nil (l := e₂ :: u) (by simp)
            rw [hm] at this; simpa using this
          have hne_wcc : wccDRows (h' :: rest') ≠ [] := by
            cases rest' with
            | nil => simp [wccDRows]
            | cons d v =>
              cases v with
              | nil => by_cases hd : d = 1 <;> simp [wccDRows, hd]
              | cons e w => simp [wccDRows]
          cases hw : wccDRows (h' :: rest') with
          | nil => exact absurd hw hne_wcc
          | cons w0 wtail =>
            have hw0 : w0 = h' + 1 := by
              have := headD_wccDRows_eq h' rest'; rw [hw] at this; simpa using this
            have he2_pos : 0 < e₂ := (hev e₂ (by simp)).1
            rw [List.isChain_cons_cons]
            exact ⟨by omega, hw ▸ (hm ▸ hc_d)⟩
    · exact ⟨k1, by simp [List.getD]; omega⟩
    · intro j
      rcases j with _ | j
      · have hev0 : (wccDRows (mapYSInvRows t)).getD 0 0 % 2 = 0 := Nat.even_iff.mp hev_d
        simp only [Nat.mul_zero, List.getD_cons_succ, List.getD_cons_zero]
        rw [hev0]; omega
      · simpa [List.getD, show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega,
          show 2 * (j + 1) + 2 = 2 * j + 2 + 2 by omega] using hpar_d j
    · intro j
      rcases j with _ | j
      · simp [List.getD]
      · simpa [List.getD, show 2 * (j + 1) = 2 * j + 2 by omega,
          show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega] using hdiff_d j
    · change symbolFromConjRowsFrom .B 0 ((k1 + k1 + 1) :: (k1 + k1) :: wccDRows (mapYSInvRows t)) =
        symbolFromConjRowsFrom .C 0 ((k1 + k1) :: t) + symbolFromConjRowsFrom .C 0 ((k1 + k1) :: t)
      simp only [symbolFromConjRowsFrom_cons]
      have h0 : rowContribution .B 0 (k1 + k1 + 1) = rowContribution .C 0 (k1 + k1) := by
        have hp1' : pairRowPositionOf .B 0 = .top := rfl
        have hp2' : pairRowPositionOf .C 0 = .bottom := rfl
        have hodd : Odd (k1 + k1 + 1) := ⟨k1, by omega⟩
        have := (prop_row_eo (ty₁ := .B) (ty₂ := .C) (i₁ := 0) (i₂ := 0) hodd).2 hp1' hp2'
        rwa [show k1 + k1 + 1 - 1 = k1 + k1 by omega] at this
      have h1 : rowContribution .B 1 (k1 + k1) = rowContribution .C 0 (k1 + k1) :=
        prop_pair_row _ rfl
      have hadd4 : ∀ x y z w : ClassicalSymbol, (x + y) + (z + w) = (x + z) + (y + w) := by
        intro x y z w
        rw [ClassicalSymbol.add_assoc, ← ClassicalSymbol.add_assoc y z w,
          ClassicalSymbol.add_comm y z, ClassicalSymbol.add_assoc z y w,
          ← ClassicalSymbol.add_assoc]
      rw [h0, h1, ← symbolFromConjRowsFrom_D_eq_B, symbolFromConjRowsFrom_add_two .D 0,
        symbolFromConjRowsFrom_C_succ_eq_D]
      change rowContribution .C 0 (k1 + k1) +
          (rowContribution .C 0 (k1 + k1) + symbolFromConjRows .D (wccDRows (mapYSInvRows t))) =
        (rowContribution .C 0 (k1 + k1) + symbolFromConjRows .D t) +
          (rowContribution .C 0 (k1 + k1) + symbolFromConjRows .D t)
      rw [hsym_d, hsym_ys, ← ClassicalSymbol.add_assoc, hadd4]

/-- On an all-odd rigid $C_k$ conjugate-row list `rows`, `wccDRows rows` is a permutation of
`rows ++ mapYSRows rows`. -/
theorem wccDRows_perm {rows : List ℕ} (h : IsRigidOddRowsC rows) :
    (wccDRows rows).Perm (rows ++ mapYSRows rows) := by
  induction rows using List.twoStepInduction with
  | nil => simp [wccDRows]
  | singleton a =>
    exfalso; obtain ⟨m, hm⟩ := h.2.2.1; simp at hm; omega
  | cons_cons a b t ih =>
    rcases h with ⟨hch, ho, hlen, hdiff⟩
    cases t with
    | nil =>
      by_cases hb : b = 1
      · subst hb
        simp only [wccDRows, ↓reduceIte, mapYSRows_pair, List.cons_append, List.nil_append]
        exact (List.Perm.swap a (a + 1) [1]).trans
          ((List.Perm.swap 1 (a + 1) []).cons a)
      · simp only [wccDRows, hb, ↓reduceIte, mapYSRows_pair, List.cons_append, List.nil_append]
        exact (List.Perm.swap a (a + 1) [b, b - 1]).trans
          ((List.Perm.swap b (a + 1) [b - 1]).cons a)
    | cons c u =>
      have ht_rig : IsRigidOddRowsC (c :: u) := by
        refine ⟨(List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).2,
          fun s hs ↦ ho s (by simp [hs]), ?_, fun j ↦ ?_⟩
        · obtain ⟨m, hm⟩ := hlen
          simp only [List.length_cons] at hm ⊢
          exact ⟨m - 1, by omega⟩
        · simpa [List.getD, show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega,
            show 2 * (j + 1) + 2 = 2 * j + 2 + 2 by omega] using hdiff (j + 1)
      have hih := ih ht_rig
      simp only [wccDRows, mapYSRows_cons_cons_cons, List.cons_append]
      have h1 : ((a + 1) :: a :: b :: (b - 1) :: wccDRows (c :: u)).Perm
          ((a + 1) :: a :: b :: (b - 1) :: ((c :: u) ++ mapYSRows (c :: u))) :=
        (((hih.cons (b - 1)).cons b).cons a).cons (a + 1)
      have h2 : ((a + 1) :: a :: b :: (b - 1) :: ((c :: u) ++ mapYSRows (c :: u))).Perm
          (a :: b :: ((c :: u) ++ (a + 1) :: (b - 1) :: mapYSRows (c :: u))) := by
        have hm1 : ((b - 1) :: ((c :: u) ++ mapYSRows (c :: u))).Perm
            ((c :: u) ++ (b - 1) :: mapYSRows (c :: u)) := List.perm_middle.symm
        have hm2 : ((a + 1) :: ((c :: u) ++ (b - 1) :: mapYSRows (c :: u))).Perm
            ((c :: u) ++ (a + 1) :: (b - 1) :: mapYSRows (c :: u)) := List.perm_middle.symm
        have hstep : ((a + 1) :: a :: b :: (b - 1) :: ((c :: u) ++ mapYSRows (c :: u))).Perm
            ((a + 1) :: a :: b :: ((c :: u) ++ (b - 1) :: mapYSRows (c :: u))) :=
          ((hm1.cons b).cons a).cons (a + 1)
        refine hstep.trans ?_
        have hswap1 : ((a + 1) :: a :: b :: ((c :: u) ++ (b - 1) :: mapYSRows (c :: u))).Perm
            (a :: b :: (a + 1) :: ((c :: u) ++ (b - 1) :: mapYSRows (c :: u))) :=
          (List.Perm.swap a (a + 1) _).trans ((List.Perm.swap b (a + 1) _).cons a)
        exact hswap1.trans ((hm2.cons b).cons a)
      exact h1.trans h2

/-- On an all-even rigid $C_k$ conjugate-row list `rows`, `wccBRows rows` is a permutation of
`rows ++ mapXSInvRows rows`. -/
theorem wccBRows_perm {rows : List ℕ} (h : IsRigidEvenRowsC rows) :
    (wccBRows rows).Perm (rows ++ mapXSInvRows rows) := by
  cases rows with
  | nil => simp [wccBRows]
  | cons e₁ t =>
    rcases h with ⟨hch, hev, hdiff⟩
    have ht_rig : IsRigidEvenRowsD t :=
      ⟨(List.isChain_cons.mp hch).2, fun s hs ↦ hev s (by simp [hs]),
        fun j ↦ by simpa [List.getD] using hdiff j⟩
    obtain ⟨_, hrig_ys, hinv, _⟩ := mapYSInvRows_spec ht_rig
    have hd_perm : (wccDRows (mapYSInvRows t)).Perm (t ++ mapYSInvRows t) := by
      have h1 := wccDRows_perm hrig_ys
      rw [hinv] at h1
      exact h1.trans List.perm_append_comm
    simp only [wccBRows, mapXSInvRows_cons, List.cons_append]
    have h1 : ((e₁ + 1) :: e₁ :: wccDRows (mapYSInvRows t)).Perm
        ((e₁ + 1) :: e₁ :: (t ++ mapYSInvRows t)) := (hd_perm.cons e₁).cons (e₁ + 1)
    have h2 : ((e₁ + 1) :: e₁ :: (t ++ mapYSInvRows t)).Perm
        (e₁ :: (t ++ (e₁ + 1) :: mapYSInvRows t)) :=
      (List.Perm.swap e₁ (e₁ + 1) _).trans (List.perm_middle.symm.cons e₁)
    exact h1.trans h2

/-- If a strictly decreasing list `l` is a permutation of `conjRows μ ++ conjRows ν`, then `l`
equals `conjRows (partwiseAdd μ ν)`. -/
theorem conjRows_partwiseAdd_eq_of_perm {m n : ℕ} {μ : m.Partition} {ν : n.Partition}
    {l : List ℕ} (hch : l.IsChain (· > ·)) (hperm : l.Perm (conjRows μ ++ conjRows ν)) :
    conjRows (partwiseAdd μ ν) = l := by
  have hperm' : (conjRows (partwiseAdd μ ν)).Perm l := by
    rw [← Multiset.coe_eq_coe]
    have h1 : ((conjRows (partwiseAdd μ ν) : List ℕ) : Multiset ℕ) =
        μ.conjugate.parts + ν.conjugate.parts := by
      rw [conjRows_partwiseAdd, Multiset.sort_eq]
    have h2 : ((conjRows μ : List ℕ) : Multiset ℕ) = μ.conjugate.parts := by
      rw [conjRows_def, Multiset.sort_eq]
    have h3 : ((conjRows ν : List ℕ) : Multiset ℕ) = ν.conjugate.parts := by
      rw [conjRows_def, Multiset.sort_eq]
    rw [h1, ← h2, ← h3, Multiset.coe_add]
    exact Multiset.coe_eq_coe.mpr hperm.symm
  exact hperm'.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    (conjRows_sortedGE (partwiseAdd μ ν)).pairwise (sortedGE_of_isChain_gt hch).pairwise

private lemma parts_eq_of_conjRows_eq {M N : ℕ} {μ : M.Partition} {ν : N.Partition}
    (h : conjRows μ = conjRows ν) : μ.parts = ν.parts := by
  have hMN : M = N := by rw [← conjRows_sum μ, ← conjRows_sum ν, h]
  subst hMN
  exact congrArg Nat.Partition.parts (eq_of_conjRows_eq h)

/-- Map $WCC$: sends a diagonal rigid semisimple $C_{2k}$ surface operator $(\rho; \rho)_C$ to the
rigid semisimple $B_{2k}$ surface operator
$(\rho_{\mathrm{even}} + X_S^{-1}\rho_{\mathrm{even}};\,
  \rho_{\mathrm{odd}} + Y_S\rho_{\mathrm{odd}})_B$. -/
@[expose] def mapWCC {k : ℕ} (ρ : (2 * k).Partition) (hr : ρ.IsRigidTypeC) :
    RigidSurfaceOpB (2 * k) :=
  let oddR := oddConjRows (conjRows ρ)
  let evR := evenConjRows (conjRows ρ)
  have hrc := (isRigidTypeC_iff_conjRows ρ).mp hr
  have hsp := split_rigidC_rows (fun s hs ↦ conjRows_pos ρ hs) hrc.1
    (fun j ↦ by simpa only [conjRow_def] using hrc.2.1 j)
    (fun j ↦ by simpa only [conjRow_def] using hrc.2.2 j)
  have hb := wccBRows_spec hsp.2.1
  have hd := wccDRows_spec hsp.1
  have hsum_split : oddR.sum + evR.sum = 2 * k :=
    (oddConjRows_sum_add_evenConjRows_sum (conjRows ρ)).trans (conjRows_sum ρ)
  have hk1 : (wccBRows evR).sum = 2 * evR.sum + 1 := hb.1
  have hk2 : (wccDRows oddR).sum = 2 * (2 * k - evR.sum) := by
    have h1 : (wccDRows oddR).sum = 2 * oddR.sum := hd.1; omega
  { k := evR.sum
    hk := by omega
    fst := ofConjRows (wccBRows evR) hk1
    snd := ofConjRows (wccDRows oddR) hk2
    fst_rigid := isRigidTypeB_ofConjRows _ hb.2.1 hk1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1
      hb.2.2.2.2.2.1
    snd_rigid := isRigidTypeD_ofConjRows _ hd.2.1 hk2 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1
      hd.2.2.2.2.2.1 }

/-- Exact identification of `mapWCC` with partwise partition addition `partwiseAdd`: splitting `ρ`
into its even-row and odd-row rigid $C$-type subpartitions `ρEven` and `ρOdd` satisfies
`ρ = ρEven + ρOdd`, `(mapWCC ρ hr).fst = ρEven + X_S^{-1} ρEven`, and
`(mapWCC ρ hr).snd = ρOdd + Y_S ρOdd` on both conjugate-row lists and underlying part multisets. -/
theorem mapWCC_eq_partwiseAdd {k : ℕ} (ρ : (2 * k).Partition) (hr : ρ.IsRigidTypeC) :
    ∃ (kE kO : ℕ) (ρEven : (2 * kE).Partition) (ρOdd : (2 * kO).Partition)
      (hrE : ρEven.IsRigidTypeC) (hrO : ρOdd.IsRigidTypeC)
      (heE : AllEvenConjRows ρEven) (hoO : AllOddConjRows ρOdd),
      kE + kO = k ∧
      conjRows ρEven = evenConjRows (conjRows ρ) ∧
      conjRows ρOdd = oddConjRows (conjRows ρ) ∧
      conjRows ρ = conjRows (partwiseAdd ρEven ρOdd) ∧
      ρ.parts = (partwiseAdd ρEven ρOdd).parts ∧
      conjRows (mapWCC ρ hr).fst = conjRows (partwiseAdd ρEven (mapXSInv ρEven hrE heE)) ∧
      (mapWCC ρ hr).fst.parts = (partwiseAdd ρEven (mapXSInv ρEven hrE heE)).parts ∧
      conjRows (mapWCC ρ hr).snd = conjRows (partwiseAdd ρOdd (mapYS ρOdd hrO hoO)) ∧
      (mapWCC ρ hr).snd.parts = (partwiseAdd ρOdd (mapYS ρOdd hrO hoO)).parts := by
  have hrc := (isRigidTypeC_iff_conjRows ρ).mp hr
  have hsp := split_rigidC_rows (fun s hs ↦ conjRows_pos ρ hs) hrc.1
    (fun j ↦ by simpa only [conjRow_def] using hrc.2.1 j)
    (fun j ↦ by simpa only [conjRow_def] using hrc.2.2 j)
  have hb := wccBRows_spec hsp.2.1
  have hd := wccDRows_spec hsp.1
  have hsum_split : (oddConjRows (conjRows ρ)).sum + (evenConjRows (conjRows ρ)).sum = 2 * k :=
    (oddConjRows_sum_add_evenConjRows_sum (conjRows ρ)).trans (conjRows_sum ρ)
  have hev_sum : Even (evenConjRows (conjRows ρ)).sum :=
    even_sum_of_allEven (fun s hs ↦ (hsp.2.1.2.1 s hs).2)
  have hodd_sum : Even (oddConjRows (conjRows ρ)).sum := even_sum_of_isRigidOddRowsC hsp.1
  let kE := (evenConjRows (conjRows ρ)).sum / 2
  let kO := (oddConjRows (conjRows ρ)).sum / 2
  have hkE : (evenConjRows (conjRows ρ)).sum = 2 * kE := by obtain ⟨m, hm⟩ := hev_sum; omega
  have hkO : (oddConjRows (conjRows ρ)).sum = 2 * kO := by obtain ⟨m, hm⟩ := hodd_sum; omega
  let ρEven : (2 * kE).Partition := ofConjRows (evenConjRows (conjRows ρ)) hkE
  let ρOdd : (2 * kO).Partition := ofConjRows (oddConjRows (conjRows ρ)) hkO
  have hcrE : conjRows ρEven = evenConjRows (conjRows ρ) :=
    conjRows_ofConjRows_of_pos _ (fun s hs ↦ (hsp.2.1.2.1 s hs).1)
      (sortedGE_of_isChain_gt hsp.2.1.1) hkE
  have hcrO : conjRows ρOdd = oddConjRows (conjRows ρ) :=
    conjRows_ofConjRows_of_pos _ (fun s hs ↦ by obtain ⟨m, rfl⟩ := hsp.1.2.1 s hs; omega)
      (sortedGE_of_isChain_gt hsp.1.1) hkO
  have hrE : ρEven.IsRigidTypeC := isRigidTypeC_of_isRigidEvenRowsC hsp.2.1 hkE
  have hrO : ρOdd.IsRigidTypeC :=
    isRigidTypeC_ofConjRows _ (fun s hs ↦ by obtain ⟨m, rfl⟩ := hsp.1.2.1 s hs; omega) hkO hsp.1.1
      (fun j ↦ by
        obtain ⟨m, hm⟩ := hsp.1.2.2.1
        by_cases h1 : 2 * j < (oddConjRows (conjRows ρ)).length
        · have h2 : 2 * j + 1 < (oddConjRows (conjRows ρ)).length := by omega
          rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
          obtain ⟨a, ha⟩ := hsp.1.2.1 _ (List.getElem_mem h1)
          obtain ⟨b, hb'⟩ := hsp.1.2.1 _ (List.getElem_mem h2)
          omega
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h1),
              List.getD_eq_default _ _ (by omega)])
      hsp.1.2.2.2
  have heE : AllEvenConjRows ρEven := fun s hs ↦ by
    rw [hcrE] at hs; exact (hsp.2.1.2.1 s hs).2
  have hoO : AllOddConjRows ρOdd := fun s hs ↦ by
    rw [hcrO] at hs; exact hsp.1.2.1 s hs
  have hcr_rho : conjRows ρ = conjRows (partwiseAdd ρEven ρOdd) := by
    refine (conjRows_partwiseAdd_eq_of_perm hrc.1 ?_).symm
    rw [hcrE, hcrO]
    exact (List.perm_append_comm.trans (oddConjRows_append_evenConjRows_perm (conjRows ρ))).symm
  have hcr_fst : conjRows (mapWCC ρ hr).fst =
      conjRows (partwiseAdd ρEven (mapXSInv ρEven hrE heE)) := by
    have h1 : conjRows (mapWCC ρ hr).fst = wccBRows (evenConjRows (conjRows ρ)) :=
      conjRows_ofConjRows_of_pos _ hb.2.1 (sortedGE_of_isChain_gt hb.2.2.1) _
    rw [h1]
    refine (conjRows_partwiseAdd_eq_of_perm hb.2.2.1 ?_).symm
    rw [mapXSInv_conjRows, hcrE]
    exact wccBRows_perm hsp.2.1
  have hcr_snd : conjRows (mapWCC ρ hr).snd =
      conjRows (partwiseAdd ρOdd (mapYS ρOdd hrO hoO)) := by
    have h2 : conjRows (mapWCC ρ hr).snd = wccDRows (oddConjRows (conjRows ρ)) :=
      conjRows_ofConjRows_of_pos _ hd.2.1 (sortedGE_of_isChain_gt hd.2.2.1) _
    rw [h2]
    refine (conjRows_partwiseAdd_eq_of_perm hd.2.2.1 ?_).symm
    rw [mapYS_conjRows, hcrO]
    exact wccDRows_perm hsp.1
  exact ⟨kE, kO, ρEven, ρOdd, hrE, hrO, heE, hoO, by omega, hcrE, hcrO, hcr_rho,
    parts_eq_of_conjRows_eq hcr_rho, hcr_fst, parts_eq_of_conjRows_eq hcr_fst, hcr_snd,
    parts_eq_of_conjRows_eq hcr_snd⟩

/-- $WCC$ preserves the symbol invariant: `(mapWCC ρ hr).symbol ~ symbolC ρ + symbolC ρ`. -/
theorem mapWCC_symbol_equiv {k : ℕ} (ρ : (2 * k).Partition) (hr : ρ.IsRigidTypeC) :
    (mapWCC ρ hr).symbol.Equiv (symbolC ρ + symbolC ρ) := by
  have hrc := (isRigidTypeC_iff_conjRows ρ).mp hr
  have hsp := split_rigidC_rows (fun s hs ↦ conjRows_pos ρ hs) hrc.1
    (fun j ↦ by simpa only [conjRow_def] using hrc.2.1 j)
    (fun j ↦ by simpa only [conjRow_def] using hrc.2.2 j)
  have hb := wccBRows_spec hsp.2.1
  have hd := wccDRows_spec hsp.1
  have h1 := (mapWCC ρ hr).symbol_equiv_conjRows
  have hcr1 : conjRows (mapWCC ρ hr).fst = wccBRows (evenConjRows (conjRows ρ)) :=
    conjRows_ofConjRows_of_pos _ hb.2.1 (sortedGE_of_isChain_gt hb.2.2.1) _
  have hcr2 : conjRows (mapWCC ρ hr).snd = wccDRows (oddConjRows (conjRows ρ)) :=
    conjRows_ofConjRows_of_pos _ hd.2.1 (sortedGE_of_isChain_gt hd.2.2.1) _
  have hadd4 : ∀ x y z w : ClassicalSymbol, (x + y) + (z + w) = (x + z) + (y + w) := by
    intro x y z w
    rw [ClassicalSymbol.add_assoc, ← ClassicalSymbol.add_assoc y z w,
      ClassicalSymbol.add_comm y z, ClassicalSymbol.add_assoc z y w, ← ClassicalSymbol.add_assoc]
  rw [hcr1, hcr2, hb.2.2.2.2.2.2, hd.2.2.2.2.2.2, ClassicalSymbol.add_comm, hadd4, hsp.2.2] at h1
  exact h1.trans (ClassicalSymbol.equiv_add
    (symbolC_equiv_symbolFromConjRows hr.1).symm
    (symbolC_equiv_symbolFromConjRows hr.1).symm)

/-! ### 5. Maps `CB_{eo}` and its inverse `mapCBeoInv` -/

/-- Map $CB_{eo}$: sends a rigid semisimple $C_n$ surface operator
$(\lambda_{\mathrm{even}}; \rho_{\mathrm{odd}})_C$ to the rigid semisimple $B_n$ surface operator
$(X_S^{-1}\lambda_{\mathrm{even}};\, Y_S\rho_{\mathrm{odd}})_B$. -/
@[expose] def mapCBeo {n : ℕ} (op : RigidSurfaceOpC n)
    (he : AllEvenConjRows op.fst) (ho : AllOddConjRows op.snd) : RigidSurfaceOpB n where
  k := op.k
  hk := op.hk
  fst := mapXSInv op.fst op.fst_rigid he
  snd := mapYS op.snd op.snd_rigid ho
  fst_rigid := mapXSInv_isRigidTypeB op.fst op.fst_rigid he
  snd_rigid := mapYS_isRigidTypeD op.snd op.snd_rigid ho

/-- Inverse map $CB_{eo}^{-1}$ (the `EO` algorithm): sends a rigid semisimple $B_n$ surface
operator $(\lambda_{\mathrm{odd}}; \rho_{\mathrm{even}})_B$ back to
$(X_S\lambda_{\mathrm{odd}};\, Y_S^{-1}\rho_{\mathrm{even}})_C$. -/
@[expose] def mapCBeoInv {n : ℕ} (op : RigidSurfaceOpB n)
    (ho : AllOddConjRows op.fst) (he : AllEvenConjRows op.snd) : RigidSurfaceOpC n where
  k := op.k
  hk := op.hk
  fst := mapXS op.fst op.fst_rigid ho
  snd := mapYSInv op.snd op.snd_rigid he
  fst_rigid := mapXS_isRigidTypeC op.fst op.fst_rigid ho
  snd_rigid := mapYSInv_isRigidTypeC op.snd op.snd_rigid he

/-- $CB_{eo}$ preserves the symbol invariant. -/
theorem mapCBeo_symbol_equiv {n : ℕ} (op : RigidSurfaceOpC n)
    (he : AllEvenConjRows op.fst) (ho : AllOddConjRows op.snd) :
    (mapCBeo op he ho).symbol.Equiv op.symbol :=
  ClassicalSymbol.equiv_add
    (mapXSInv_symbol_equiv op.fst op.fst_rigid he)
    (lemma_sys op.snd op.snd_rigid ho)

/-- $CB_{eo}^{-1}$ preserves the symbol invariant. -/
theorem mapCBeoInv_symbol_equiv {n : ℕ} (op : RigidSurfaceOpB n)
    (ho : AllOddConjRows op.fst) (he : AllEvenConjRows op.snd) :
    (mapCBeoInv op ho he).symbol.Equiv op.symbol :=
  ClassicalSymbol.equiv_add
    (lemma_sxs op.fst op.fst_rigid ho)
    (mapYSInv_symbol_equiv op.snd op.snd_rigid he)

/-- `mapCBeoInv` is the exact left inverse of `mapCBeo`. -/
theorem mapCBeoInv_mapCBeo {n : ℕ} (op : RigidSurfaceOpC n)
    (he : AllEvenConjRows op.fst) (ho : AllOddConjRows op.snd) :
    let op' := mapCBeo op he ho
    mapCBeoInv op' (mapXSInv_allOdd op.fst op.fst_rigid he) (mapYS_allEven op.snd op.snd_rigid ho) =
      op := by
  cases op with
  | mk k hk fst snd fst_rigid snd_rigid =>
    simp only [mapCBeo, mapCBeoInv, mapXS_mapXSInv, mapYSInv_mapYS]

/-- `mapCBeo` is the exact left inverse of `mapCBeoInv`. -/
theorem mapCBeo_mapCBeoInv {n : ℕ} (op : RigidSurfaceOpB n)
    (ho : AllOddConjRows op.fst) (he : AllEvenConjRows op.snd) :
    let op' := mapCBeoInv op ho he
    mapCBeo op' (mapXS_allEven op.fst op.fst_rigid ho) (mapYSInv_allOdd op.snd op.snd_rigid he) =
      op := by
  cases op with
  | mk k hk fst snd fst_rigid snd_rigid =>
    simp only [mapCBeo, mapCBeoInv, mapXSInv_mapXS, mapYS_mapYSInv]

end Papers.arxiv_1711_03463
