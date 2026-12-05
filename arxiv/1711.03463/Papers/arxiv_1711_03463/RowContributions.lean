/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import «Papers».arxiv_1711_03463.SurfaceOperators

/-!
# Conjugate-Row Contributions to Symbols and Same-Theory Symbol-Preserving Maps

This module formalizes Sections 3.1–3.2 (Propositions 3.1–3.2, Lemma 3.1, Tables 1–4, and Fig. 10)
of Chuanzhong Li and Bao Shou, *Rigid Surface Operator and Symbol Invariant of Partitions*
(`arXiv:1711.03463v3`):

- Concrete verification of Example Eq. (3.16) ($\lambda = 3^2 2^2 1^2$ in type $D_6$).
- Exact Table 1 row-contribution evaluation and `PairRowPosition` classification (`top` vs `bottom`
  of pairwise rows, with the leading row in types $B_n$ and $D_n$ occupying the `top` position as
  in Figs. 4 and 5).
- **Proposition 3.1** and Table 2: rows occupying the same pairwise position (`top` or `bottom`)
  and having the same length contribute identically to the symbol across types $B_n$, $C_n$, and
  $D_n$.
- **Lemma 3.1**: pairwise row blocks of lengths `(2n + 1, 2m + 1)` or `(2n, 2m)` have identical
  symbol contributions across all three classical types $B_n$, $C_n$, and $D_n$.
- **Proposition 3.2** and Tables 3–4: parity-flip equivalences between odd/even rows differing in
  length by $\pm 1$.
- Same-theory symbol-preserving operations **$D_{e1221}$** (Fig. 10, bottom) and **$S_{e1221}$**
  (Fig. 10, top), with proofs that both preserve total rank and the symbol invariant.

## Main declarations

- `Papers.arxiv_1711_03463.example_D6_3_3_2_2_1_1`
- `Papers.arxiv_1711_03463.PairRowPosition`, `Papers.arxiv_1711_03463.pairRowPositionOf`,
  `Papers.arxiv_1711_03463.pairRowContribution`
- `Papers.arxiv_1711_03463.prop_pair_row`, `Papers.arxiv_1711_03463.lemma_pair`,
  `Papers.arxiv_1711_03463.prop_row_eo`
- `Papers.arxiv_1711_03463.mapDe1221Rows`,
  `Papers.arxiv_1711_03463.mapDe1221Rows_preserves_sum_and_symbol`
- `Papers.arxiv_1711_03463.mapSe1221Rows`,
  `Papers.arxiv_1711_03463.mapSe1221Rows_preserves_sum_and_symbol`

## Source correspondence

- `arXiv:1711.03463v3` (`Rigid_surface_operators_and_Symbol_Invariant_of_Partitions.tex`):
  - Section 3.1 (Example Eq. (3.16), L510–522) ↔ `example_D6_3_3_2_2_1_1`
  - Section 3.1 (Table 1, Figs. 3–5, Proposition 3.1, Table 2, L524–637) ↔ `PairRowPosition`,
    `pairRowPositionOf`, `pairRowContribution`, `prop_pair_row`, `table_tsyn`
  - Section 3.1 (Fig. 6, Lemma 3.1, L640–662) ↔ `lemma_pair`
  - Section 3.1 (Figs. 7–8, Tables 3–4, Proposition 3.2, L667–728) ↔ `prop_row_eo`,
    `pairRowContribution_odd_eq_even`
  - Section 3.2 (Fig. 10, $S_{e1221}$ top, $D_{e1221}$ bottom, L756–767) ↔ `mapDe1221Rows`,
    `mapSe1221Rows`, `mapDe1221Rows_preserves_sum_and_symbol`,
    `mapSe1221Rows_preserves_sum_and_symbol`
-/

public section

open Nat.Partition

namespace Papers.arxiv_1711_03463

/-! ### 1. Concrete type-$D_6$ example $\lambda = 3^2 2^2 1^2$ -/

/-- For the type-$D_6$ partition $\lambda = 3^2 2^2 1^2$ (conjugate rows `[6, 4, 2]`, which lies
in $\mathcal{P}_1(12)$ and contains part `1`, though it is non-rigid since $n_1 = 2$ and
$n_3 = 2$), the individual row contributions are `⟨[1, 1, 1], []⟩`, `⟨[], [1, 1]⟩`, and
`⟨[1], []⟩`, summing to `⟨[1, 1, 2], [1, 1]⟩`, which is equivalent to `symbolD λ`. -/
theorem example_D6_3_3_2_2_1_1 :
    ∃ μ : (2 * 6).Partition,
      μ.IsEvenPartEvenMult ∧
      conjRows μ = [6, 4, 2] ∧
      rowContribution .D 0 6 = ⟨[1, 1, 1], []⟩ ∧
      rowContribution .D 1 4 = ⟨[], [1, 1]⟩ ∧
      rowContribution .D 2 2 = ⟨[1], []⟩ ∧
      (symbolD μ).Equiv ⟨[1, 1, 2], [1, 1]⟩ := by
  let μ : (2 * 6).Partition := ofConjRows [6, 4, 2] rfl
  have hcr : conjRows μ = [6, 4, 2] :=
    conjRows_ofConjRows_of_pos [6, 4, 2] (by decide) (sortedGE_of_isChain_gt (by decide)) rfl
  have heven : μ.IsEvenPartEvenMult := by
    rw [isEvenPartEvenMult_iff_conjRow_mod_two]
    intro j
    rw [conjRow_def, conjRow_def, hcr]
    rcases j with _ | j
    · decide
    · rw [List.getD_eq_default _ _ (by dsimp; omega), List.getD_eq_default _ _ (by dsimp; omega)]
  have hmem1 : (1 : ℕ) ∈ μ.parts := by
    have hcnt : μ.parts.count 1 = 2 := by
      rw [count_succ_eq_conjRow_sub, conjRow_def, conjRow_def, hcr]
      decide
    exact Multiset.count_pos.mp (by omega)
  refine ⟨μ, heven, hcr, ?_, ?_, ?_, ?_⟩
  · simp [rowContribution_def]
  · simp [rowContribution_def]
  · simp [rowContribution_def]
  · refine (symbolD_equiv_symbolFromConjRows_of_mem_one heven (Or.inr hmem1)).trans ?_
    rw [hcr, symbolFromConjRows_def]
    simp only [symbolFromConjRowsFrom_cons, symbolFromConjRowsFrom_nil, ClassicalSymbol.add_zero]
    rw [rowContribution_def, rowContribution_def, rowContribution_def]
    ext <;> simp [addRight_def, stripLeadingZeros_def]

/-! ### 2. Pairwise row positions and universal row contributions -/

/-- Position of a conjugate row within its pairwise block:
- `top`: the upper (shorter, second in `0`-indexed descending order of a pair, or the unpaired
  first row `i = 0` in types $B_n$ and $D_n$);
- `bottom`: the lower (longer, first in `0`-indexed descending order of a pair).

In bottom-justified (French) Young-tableau drawings with the longest row at the bottom, a pairwise
block consists of a longer `bottom` row (first row of the pair) and a shorter `top` row (second
row of the pair). -/
inductive PairRowPosition where
  | top : PairRowPosition
  | bottom : PairRowPosition
deriving DecidableEq, Repr

/-- The `PairRowPosition` of the `0`-indexed conjugate row `i` in Lie type `ty`:
- In types $B_n$ and $D_n$: row `0` is `top`, and for each pairwise block `(2k+1, 2k+2)`, row
  `2k+1` is `bottom` and row `2k+2` is `top`.
- In type $C_n$: for each pairwise block `(2k, 2k+1)`, row `2k` is `bottom` and row `2k+1` is
  `top`. -/
@[expose] def pairRowPositionOf (ty : ClassicalType) (i : ℕ) : PairRowPosition :=
  match ty with
  | .B | .D => if i % 2 == 1 then .bottom else .top
  | .C => if i % 2 == 0 then .bottom else .top

theorem pairRowPositionOf_def (ty : ClassicalType) (i : ℕ) :
    pairRowPositionOf ty i =
      match ty with
      | .B | .D => if i % 2 == 1 then .bottom else .top
      | .C => if i % 2 == 0 then .bottom else .top :=
  rfl

@[simp] theorem pairRowPositionOf_B (i : ℕ) :
    pairRowPositionOf .B i = if i % 2 == 1 then .bottom else .top := rfl

@[simp] theorem pairRowPositionOf_D (i : ℕ) :
    pairRowPositionOf .D i = if i % 2 == 1 then .bottom else .top := rfl

@[simp] theorem pairRowPositionOf_C (i : ℕ) :
    pairRowPositionOf .C i = if i % 2 == 0 then .bottom else .top := rfl

/-- Universal symbol contribution of a conjugate row of length `s` in position `pos`, completely
independent of the Lie type $B_n$, $C_n$, or $D_n$:
- odd `s = 2n + 1`, `top`:    `⟨[], replicate n 1⟩`
- odd `s = 2n + 1`, `bottom`: `⟨replicate (n + 1) 1, []⟩`
- even `s = 2m`, `bottom`:    `⟨[], replicate m 1⟩`
- even `s = 2m`, `top`:       `⟨replicate m 1, []⟩`. -/
@[expose] def pairRowContribution (pos : PairRowPosition) (s : ℕ) : ClassicalSymbol :=
  if s % 2 == 1 then
    match pos with
    | .bottom => ⟨List.replicate ((s + 1) / 2) 1, []⟩
    | .top => ⟨[], List.replicate ((s - 1) / 2) 1⟩
  else
    match pos with
    | .bottom => ⟨[], List.replicate (s / 2) 1⟩
    | .top => ⟨List.replicate (s / 2) 1, []⟩

/-- Exact formula for `rowContribution` in terms of `pairRowPositionOf`. -/
theorem rowContribution_eq_pairRowContribution (ty : ClassicalType) (i s : ℕ) :
    rowContribution ty i s = pairRowContribution (pairRowPositionOf ty i) s := by
  cases ty <;>
    simp only [rowContribution_def, pairRowContribution, pairRowPositionOf] <;>
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
    rcases Nat.mod_two_eq_zero_or_one s with hs | hs <;>
    simp [hi, hs]

/-- With the same position in pairwise rows, a conjugate row of length `s` has the exact same
contribution to the symbol in the $B_n$, $D_n$, and $C_n$ theories. -/
theorem prop_pair_row {ty₁ ty₂ : ClassicalType} {i₁ i₂ : ℕ} (s : ℕ)
    (hpos : pairRowPositionOf ty₁ i₁ = pairRowPositionOf ty₂ i₂) :
    rowContribution ty₁ i₁ s = rowContribution ty₂ i₂ s := by
  rw [rowContribution_eq_pairRowContribution, rowContribution_eq_pairRowContribution, hpos]

/-- Explicit evaluation of `pairRowContribution` on all four `(parity, position)` combinations. -/
theorem table_tsyn (n : ℕ) :
    pairRowContribution .top (2 * n + 1) = ⟨[], List.replicate n 1⟩ ∧
    pairRowContribution .bottom (2 * n + 1) = ⟨List.replicate (n + 1) 1, []⟩ ∧
    pairRowContribution .bottom (2 * n) = ⟨[], List.replicate n 1⟩ ∧
    pairRowContribution .top (2 * n) = ⟨List.replicate n 1, []⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [pairRowContribution, show (2 * n + 1) % 2 = 1 by omega]
  · simp [pairRowContribution, show (2 * n + 1) % 2 = 1 by omega,
      show (2 * n + 1 + 1) / 2 = n + 1 by omega]
  · simp [pairRowContribution, show (2 * n) % 2 = 0 by omega]
  · simp [pairRowContribution, show (2 * n) % 2 = 0 by omega]

/-- The leading conjugate row (`i = 0`) in types $B_n$ and $D_n$ occupies the `top` position and
therefore has the exact same contribution to the symbol as the `top` (second) row of any pairwise
block in $B_n$, $C_n$, or $D_n$. -/
theorem leading_row_BD_eq_pair_top (ty : ClassicalType) (k s : ℕ) :
    rowContribution .B 0 s = rowContribution .D 0 s ∧
      rowContribution .B 0 s =
        rowContribution ty (match ty with | .C => 2 * k + 1 | .B | .D => 2 * k + 2) s := by
  refine ⟨rfl, prop_pair_row s ?_⟩
  cases ty <;> simp

/-! ### 3. Symbol contributions of pairwise row blocks -/

/-- The combined symbol contribution of a pairwise block consisting of a `bottom` row of length
`b` followed by a `top` row of length `a` is identical in types $B_n$, $C_n$, and $D_n$:
- for odd rows `b = 2 * m + 1`, `a = 2 * n + 1`: `⟨replicate (m + 1) 1, replicate n 1⟩`;
- for even rows `b = 2 * m`, `a = 2 * n`: `⟨replicate n 1, replicate m 1⟩`. -/
theorem lemma_pair (ty : ClassicalType) (k : ℕ) :
    let idx := match ty with | .C => 2 * k | .B | .D => 2 * k + 1
    (∀ m n : ℕ,
      rowContribution ty idx (2 * m + 1) + rowContribution ty (idx + 1) (2 * n + 1) =
        ⟨List.replicate (m + 1) 1, List.replicate n 1⟩) ∧
    (∀ m n : ℕ,
      rowContribution ty idx (2 * m) + rowContribution ty (idx + 1) (2 * n) =
        ⟨List.replicate n 1, List.replicate m 1⟩) := by
  dsimp only
  set idx := match ty with | .C => 2 * k | .B | .D => 2 * k + 1
  have hbot : pairRowPositionOf ty idx = .bottom := by
    cases ty <;> simp [idx]
  have htop : pairRowPositionOf ty (idx + 1) = .top := by
    cases ty <;> simp [idx, Nat.add_mod]
  constructor
  · intro m n
    rw [rowContribution_eq_pairRowContribution, rowContribution_eq_pairRowContribution, hbot, htop,
      (table_tsyn m).2.1, (table_tsyn n).1]
    ext <;> simp [addRight_nil_left, addRight_nil_right]
  · intro m n
    rw [rowContribution_eq_pairRowContribution, rowContribution_eq_pairRowContribution, hbot, htop,
      (table_tsyn m).2.2.1, (table_tsyn n).2.2.2]
    ext <;> simp [addRight_nil_left, addRight_nil_right]

/-! ### 4. Cross-parity row-contribution equivalences -/

/-- Cross-parity row-contribution equivalences across classical Lie types:
1. The `bottom` (first) row of odd pairwise rows of odd length `L` has the same symbol contribution
   as the `top` (second) row of even pairwise rows of length `L + 1`, in the same or different
   classical theories.
2. The `top` (second) row of odd pairwise rows of odd length `L` has the same symbol contribution
   as the `bottom` (first) row of even pairwise rows of length `L - 1`, in the same or different
   classical theories. -/
theorem prop_row_eo {ty₁ ty₂ : ClassicalType} {i₁ i₂ L : ℕ} (hL : Odd L) :
    (pairRowPositionOf ty₁ i₁ = .bottom → pairRowPositionOf ty₂ i₂ = .top →
      rowContribution ty₁ i₁ L = rowContribution ty₂ i₂ (L + 1)) ∧
    (pairRowPositionOf ty₁ i₁ = .top → pairRowPositionOf ty₂ i₂ = .bottom →
      rowContribution ty₁ i₁ L = rowContribution ty₂ i₂ (L - 1)) := by
  obtain ⟨m, rfl⟩ := hL
  refine ⟨fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_⟩
  · rw [rowContribution_eq_pairRowContribution, rowContribution_eq_pairRowContribution, h1, h2,
      (table_tsyn m).2.1, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, (table_tsyn (m + 1)).2.2.2]
  · rw [rowContribution_eq_pairRowContribution, rowContribution_eq_pairRowContribution, h1, h2,
      (table_tsyn m).1, show 2 * m + 1 - 1 = 2 * m by omega, (table_tsyn m).2.2.1]

/-- Cross-parity row-contribution identities stated directly on `pairRowContribution`. -/
theorem pairRowContribution_odd_eq_even (m : ℕ) :
    pairRowContribution .bottom (2 * m + 1) = pairRowContribution .top (2 * (m + 1)) ∧
    pairRowContribution .top (2 * m + 1) = pairRowContribution .bottom (2 * m) := by
  rw [(table_tsyn m).2.1, (table_tsyn (m + 1)).2.2.2, (table_tsyn m).1, (table_tsyn m).2.2.1]
  exact ⟨rfl, rfl⟩

/-! ### 5. Helper: modifying a single row in `symbolFromConjRows` -/

/-- Replacing the `idx`-th entry of `rows` with `v` updates `symbolFromConjRows` by replacing
`rowContribution ty idx rows[idx]` with `rowContribution ty idx v` (in the additive sense). -/
theorem symbolFromConjRowsFrom_set_add_eq (ty : ClassicalType) (i : ℕ) (rows : List ℕ)
    (idx : ℕ) (hidx : idx < rows.length) (v : ℕ) :
    symbolFromConjRowsFrom ty i (rows.set idx v) + rowContribution ty (i + idx) rows[idx] =
      symbolFromConjRowsFrom ty i rows + rowContribution ty (i + idx) v := by
  induction rows generalizing i idx with
  | nil => simp at hidx
  | cons a t ih =>
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, symbolFromConjRowsFrom_cons, Nat.add_zero,
        List.getElem_cons_zero]
      rw [ClassicalSymbol.add_assoc, ClassicalSymbol.add_comm (symbolFromConjRowsFrom ty (i + 1) t),
        ← ClassicalSymbol.add_assoc, ClassicalSymbol.add_comm (rowContribution ty i v),
        ClassicalSymbol.add_assoc, ClassicalSymbol.add_comm (rowContribution ty i v),
        ← ClassicalSymbol.add_assoc]
    | succ idx =>
      have hidx' : idx < t.length := by simpa using hidx
      simp only [List.set_cons_succ, symbolFromConjRowsFrom_cons, List.getElem_cons_succ]
      rw [ClassicalSymbol.add_assoc, ClassicalSymbol.add_assoc,
        show i + (idx + 1) = (i + 1) + idx by omega, ih (i + 1) idx hidx']

/-- Swapping the `idx₁`-th entry of `rows₁` (type `ty₁`) with a new value `v₁` and the
`idx₂`-th entry of `rows₂` (type `ty₂`) with `v₂` preserves the combined symbol whenever the
sum of the two replaced row contributions equals the sum of the two original row contributions. -/
theorem symbolFromConjRows_swap_two {ty₁ ty₂ : ClassicalType} {rows₁ rows₂ : List ℕ}
    {idx₁ idx₂ v₁ v₂ : ℕ} (h1 : idx₁ < rows₁.length) (h2 : idx₂ < rows₂.length)
    (heq : rowContribution ty₁ idx₁ v₁ + rowContribution ty₂ idx₂ v₂ =
      rowContribution ty₁ idx₁ rows₁[idx₁] + rowContribution ty₂ idx₂ rows₂[idx₂]) :
    symbolFromConjRows ty₁ (rows₁.set idx₁ v₁) + symbolFromConjRows ty₂ (rows₂.set idx₂ v₂) =
      symbolFromConjRows ty₁ rows₁ + symbolFromConjRows ty₂ rows₂ := by
  have hsplit : ∀ (ty : ClassicalType) (i : ℕ) (l : List ℕ) (k : ℕ) (hk : k < l.length) (w : ℕ),
      ∃ rest : ClassicalSymbol,
        symbolFromConjRowsFrom ty i l = rowContribution ty (i + k) l[k] + rest ∧
        symbolFromConjRowsFrom ty i (l.set k w) = rowContribution ty (i + k) w + rest := by
    intro ty i l k hk w
    induction l generalizing i k with
    | nil => simp at hk
    | cons a t ih =>
      cases k with
      | zero =>
        refine ⟨symbolFromConjRowsFrom ty (i + 1) t, ?_, ?_⟩ <;> simp
      | succ k =>
        obtain ⟨rest, hr1, hr2⟩ := ih (i + 1) k (by simpa using hk)
        refine ⟨rowContribution ty i a + rest, ?_, ?_⟩
        · simp only [symbolFromConjRowsFrom_cons, List.getElem_cons_succ, hr1,
            show i + (k + 1) = (i + 1) + k by omega]
          rw [← ClassicalSymbol.add_assoc, ClassicalSymbol.add_comm (rowContribution ty i a),
            ClassicalSymbol.add_assoc]
        · simp only [List.set_cons_succ, symbolFromConjRowsFrom_cons, hr2,
            show i + (k + 1) = (i + 1) + k by omega]
          rw [← ClassicalSymbol.add_assoc, ClassicalSymbol.add_comm (rowContribution ty i a),
            ClassicalSymbol.add_assoc]
  have hadd4 : ∀ a b c d : ClassicalSymbol, (a + b) + (c + d) = (a + c) + (b + d) := by
    intro a b c d
    rw [ClassicalSymbol.add_assoc, ← ClassicalSymbol.add_assoc b c d,
      ClassicalSymbol.add_comm b c, ClassicalSymbol.add_assoc c b d, ← ClassicalSymbol.add_assoc]
  obtain ⟨r₁, hr₁, hr₁'⟩ := hsplit ty₁ 0 rows₁ idx₁ h1 v₁
  obtain ⟨r₂, hr₂, hr₂'⟩ := hsplit ty₂ 0 rows₂ idx₂ h2 v₂
  simp only [Nat.zero_add] at hr₁ hr₁' hr₂ hr₂'
  rw [symbolFromConjRows_def, symbolFromConjRows_def, symbolFromConjRows_def,
    symbolFromConjRows_def, hr₁, hr₁', hr₂, hr₂', hadd4 _ r₁ _ r₂, hadd4 _ r₁ _ r₂, heq]

/-! ### 6. Same-theory symbol-preserving maps $D_{e1221}$ and $S_{e1221}$ -/

/-- Map $D_{e1221}$ on conjugate-row lists `(rowsB, rowsD)` of a $B_n$ surface operator
$(\lambda'; \lambda'')_B$: swaps a row at index `i₁` of `rowsB` with a row at index `i₂` of
`rowsD` occupying the same pairwise position (`pairRowPositionOf .B i₁ =
pairRowPositionOf .D i₂`, e.g. both `bottom` rows of even pairwise blocks). -/
@[expose] def mapDe1221Rows (rowsB rowsD : List ℕ) (i₁ i₂ : ℕ) : List ℕ × List ℕ :=
  (rowsB.set i₁ (rowsD.getD i₂ 0), rowsD.set i₂ (rowsB.getD i₁ 0))

/-- $D_{e1221}$ preserves total box count (rank) and the combined $B_n$ symbol. -/
theorem mapDe1221Rows_preserves_sum_and_symbol {rowsB rowsD : List ℕ} {i₁ i₂ : ℕ}
    (h1 : i₁ < rowsB.length) (h2 : i₂ < rowsD.length)
    (hpos : pairRowPositionOf .B i₁ = pairRowPositionOf .D i₂) :
    let p := mapDe1221Rows rowsB rowsD i₁ i₂
    p.1.sum + p.2.sum = rowsB.sum + rowsD.sum ∧
    symbolFromConjRows .B p.1 + symbolFromConjRows .D p.2 =
      symbolFromConjRows .B rowsB + symbolFromConjRows .D rowsD := by
  dsimp only [mapDe1221Rows]
  have hg1 : rowsB.getD i₁ 0 = rowsB[i₁] := by simp [List.getD, h1]
  have hg2 : rowsD.getD i₂ 0 = rowsD[i₂] := by simp [List.getD, h2]
  rw [hg1, hg2]
  constructor
  · have hsum_set : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length) (v : ℕ),
        (l.set i v).sum + l[i] = l.sum + v := by
      intro l i hi v
      induction l generalizing i with
      | nil => simp at hi
      | cons a t ih =>
        cases i with
        | zero => simp; omega
        | succ i =>
          have := ih i (by simpa using hi)
          simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
          omega
    have hs1 := hsum_set rowsB i₁ h1 rowsD[i₂]
    have hs2 := hsum_set rowsD i₂ h2 rowsB[i₁]
    omega
  · apply symbolFromConjRows_swap_two h1 h2
    rw [prop_pair_row rowsD[i₂] hpos, prop_pair_row rowsB[i₁] hpos.symm, ClassicalSymbol.add_comm]

/-- Map $S_{e1221}$ on conjugate-row lists `(rowsB, rowsD)` of a $B_n$ surface operator
$(\lambda'; \lambda'')_B$: swaps a `bottom` even row of length `2m₁` at index `i₁` of `rowsB` with
a `top` odd row of length `2n₂ + 1` at index `i₂` of `rowsD`, replacing `2m₁` with `2n₂ + 1 - 1 =
2n₂` in `rowsB` and `2n₂ + 1` with `2m₁ + 1` in `rowsD` (moving one box from the odd row to the
even row). -/
@[expose] def mapSe1221Rows (rowsB rowsD : List ℕ) (i₁ i₂ : ℕ) : List ℕ × List ℕ :=
  (rowsB.set i₁ (rowsD.getD i₂ 0 - 1), rowsD.set i₂ (rowsB.getD i₁ 0 + 1))

/-- $S_{e1221}$ preserves total box count (rank) and the combined $B_n$ symbol. -/
theorem mapSe1221Rows_preserves_sum_and_symbol {rowsB rowsD : List ℕ} {i₁ i₂ : ℕ}
    (h1 : i₁ < rowsB.length) (h2 : i₂ < rowsD.length)
    (hp1 : pairRowPositionOf .B i₁ = .bottom) (hp2 : pairRowPositionOf .D i₂ = .top)
    (heven : Even rowsB[i₁]) (hodd : Odd rowsD[i₂]) :
    let p := mapSe1221Rows rowsB rowsD i₁ i₂
    p.1.sum + p.2.sum = rowsB.sum + rowsD.sum ∧
    symbolFromConjRows .B p.1 + symbolFromConjRows .D p.2 =
      symbolFromConjRows .B rowsB + symbolFromConjRows .D rowsD := by
  dsimp only [mapSe1221Rows]
  have hg1 : rowsB.getD i₁ 0 = rowsB[i₁] := by simp [List.getD, h1]
  have hg2 : rowsD.getD i₂ 0 = rowsD[i₂] := by simp [List.getD, h2]
  rw [hg1, hg2]
  obtain ⟨m₁, hm₁⟩ := heven
  obtain ⟨n₂, hn₂⟩ := hodd
  constructor
  · have hsum_set : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length) (v : ℕ),
        (l.set i v).sum + l[i] = l.sum + v := by
      intro l i hi v
      induction l generalizing i with
      | nil => simp at hi
      | cons a t ih =>
        cases i with
        | zero => simp; omega
        | succ i =>
          have := ih i (by simpa using hi)
          simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
          omega
    have hs1 := hsum_set rowsB i₁ h1 (rowsD[i₂] - 1)
    have hs2 := hsum_set rowsD i₂ h2 (rowsB[i₁] + 1)
    omega
  · apply symbolFromConjRows_swap_two h1 h2
    have hA : rowContribution .B i₁ (rowsD[i₂] - 1) = rowContribution .D i₂ rowsD[i₂] := by
      exact ((prop_row_eo (ty₁ := .D) (ty₂ := .B) (i₁ := i₂) (i₂ := i₁)
        ⟨n₂, hn₂⟩).2 hp2 hp1).symm
    have hB : rowContribution .D i₂ (rowsB[i₁] + 1) = rowContribution .B i₁ rowsB[i₁] := by
      have hodd' : Odd (rowsB[i₁] + 1) := ⟨m₁, by omega⟩
      have hsub : rowsB[i₁] + 1 - 1 = rowsB[i₁] := Nat.add_sub_cancel _ 1
      have := (prop_row_eo (ty₁ := .D) (ty₂ := .B) (i₁ := i₂) (i₂ := i₁) hodd').2 hp2 hp1
      rwa [hsub] at this
    rw [hA, hB, ClassicalSymbol.add_comm]

end Papers.arxiv_1711_03463
