/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import «Papers».arxiv_1711_03463.Algorithms
import Mathlib.Tactic.NormNum

/-!
# Type I/II Mismatches, $D_n$ Self-Duality, Enumeration, and Counterexample Witnesses

This module formalizes Sections 4.5–4.7 (Figs. 27–30, $D_n$ self-duality, and Table 5) together
with the exact generating-series count (Eq. (4.30)) and machine-checked counterexample witnesses
for Chuanzhong Li and Bao Shou, *Rigid Surface Operator and Symbol Invariant of Partitions*
(`arXiv:1711.03463v3`):

- **Section 4.5 (Type II problematic surface operators & algorithms $OE$/$EO$)**:
  - `algOE` ($(\lambda_{\mathrm{even}}, \rho_{\mathrm{odd}})_C \mapsto
    (X_S^{-1}\lambda_{\mathrm{even}}, Y_S\rho_{\mathrm{odd}})_B$) and `algEO`
    ($(\lambda'_{\mathrm{odd}}, \rho'_{\mathrm{even}})_B \mapsto
    (X_S\lambda'_{\mathrm{odd}}, Y_S^{-1}\rho'_{\mathrm{even}})_C$) are exact symbol-preserving
    mutual inverses (`algOE_algEO`, `algEO_algOE`).
  - **Fig. 28**: pairwise-block insertion between all-even and all-odd factors induces a
    symbol-preserving correspondence conjugated by `algOE`/`algEO`.
  - **Fig. 29**: moving a leading block from $B_1$ onto $D_2$ produces a rigid $B_n$ operator with
    the same symbol that lies outside the image of `algOE` (realized explicitly at rank $n = 6$ by
    rows 18 and 19 of Appendix A: `([5], [6, 2])` and `([5, 2], [6])` vs. the unique $C_6$ dual
    `([4], [5, 3])`).
- **Section 4.6 ($D_n$ self-duality)**: the identity self-duality map `mapDId` on
  `RigidSurfaceOpD n` preserves rigidity, dimension, and symbol.
- **Section 4.7 (Table 5 classification)**: explicit predicates `IsTypeIC`, `IsTypeIB`,
  `IsTypeIIC`, `IsTypeIIB` matching Table 5.
- **Exact computable enumeration & Eq. (4.30)**:
  - Computable, provably sound-and-complete enumerators `enumRigidRowsB`, `enumRigidRowsC`,
    `enumRigidRowsD`, `enumRigidOpBRows`, `enumRigidOpCRows` (unordered pairs represented with
    `r₁ ≤ r₂` lexicographically).
  - Exact operator counts for $n = 1, \dots, 6$ proving `#B_n - #C_n = 0, 0, 0, 1, 2, 4`, which
    confirm the generating-series coefficients $q^9 + 2q^{11} + 4q^{13} + \cdots$ of Eq. (4.30)
    correspond to partition size $2n + 1$ rather than rank $n$ (see `README.md` Note 4).
- **Genuine unmatched Type `IB` and Type `IC` witnesses**:
  - Rank $n = 4$: `([3, 2], [4])` (i.e. $(2^2 1;\, 1^4)_B$) satisfies `IsTypeIB` and has **zero**
    rigid $C_4$ surface operators with equivalent symbol.
  - Rank $n = 10$: `([6, 4], [5, 3, 2])` (i.e. $(2^4 1^2;\, 3^2 2 1^2)_C$) satisfies `IsTypeIC` and
    has **zero** rigid $B_{10}$ surface operators with equivalent symbol.
- **Rank-7 counterexample for Type `IC` / `IB` duals (Sections 4.2–4.3 & Table 5)**:
  - At rank $n = 7$, `([4], [5, 3, 2])` satisfies `IsTypeIC` and `([5, 2], [6, 2])` satisfies
    `IsTypeIB`, yet both are rigid and share the exact same normalized symbol
    `⟨[1, 1, 1], [1, 3]⟩` and the exact same complex dimension `74` (see `README.md` Note 1).

## Main declarations

- `Papers.arxiv_1711_03463.algOE`, `Papers.arxiv_1711_03463.algEO`,
  `Papers.arxiv_1711_03463.algEO_algOE`, `Papers.arxiv_1711_03463.algOE_algEO`
- `Papers.arxiv_1711_03463.mapDId`, `Papers.arxiv_1711_03463.IsTypeIC`,
  `Papers.arxiv_1711_03463.IsTypeIB`, `Papers.arxiv_1711_03463.IsTypeIIC`,
  `Papers.arxiv_1711_03463.IsTypeIIB`
- `Papers.arxiv_1711_03463.enumStrictDec`, `Papers.arxiv_1711_03463.enumRigidOpBRows`,
  `Papers.arxiv_1711_03463.enumRigidOpCRows`,
  `Papers.arxiv_1711_03463.mem_enumRigidOpBRows_iff`,
  `Papers.arxiv_1711_03463.mem_enumRigidOpCRows_iff`
- `Papers.arxiv_1711_03463.excess_counts_rank_1_to_6` (Eq. (4.30); `README.md` Note 4)
- `Papers.arxiv_1711_03463.exists_unmatched_typeIB_rank4`,
  `Papers.arxiv_1711_03463.exists_unmatched_typeIC_rank10`
- `Papers.arxiv_1711_03463.erratum1_typeIC_typeIB_have_dual_rank7` (rank-7 counterexample;
  `README.md` Note 1)
- `Papers.arxiv_1711_03463.fig_noto2_rank6_witness` (Type II mismatch witness at rank 6)

## Source correspondence

- `arXiv:1711.03463v3` (`Rigid_surface_operators_and_Symbol_Invariant_of_Partitions.tex`):
  - Section 4.5 (Figs. 27–29, maps $OE$, $EO$, L1238–1285) ↔ `algOE`, `algEO`,
    `fig_noto1_correspondence`, `fig_noto2_rank6_witness`
  - Section 4.6 (map $\mathbf{1}$, L1287–1291) ↔ `mapDId`, `mapDId_symbol_and_dim`
  - Section 4.7 (Table 5, Fig. 30, L1302–1375) and Section 4 (Eq. (4.30), L957–960) ↔ `IsTypeIC`,
    `IsTypeIB`, `IsTypeIIC`, `IsTypeIIB`, `excess_counts_rank_1_to_6`,
    `exists_unmatched_typeIB_rank4`, `exists_unmatched_typeIC_rank10`,
    `erratum1_typeIC_typeIB_have_dual_rank7`
-/

public section

open Nat.Partition

namespace Papers.arxiv_1711_03463

/-! ### 1. Algorithms $OE$ and $EO$ and Type II mismatch -/

/-- Algorithm $OE$: sends a rigid $C_n$ surface operator
$(\lambda_{\mathrm{even}}; \rho_{\mathrm{odd}})_C$ to the rigid $B_n$ surface operator
$(X_S^{-1}\lambda_{\mathrm{even}}; Y_S\rho_{\mathrm{odd}})_B$. Coincides with `mapCBeo`. -/
@[expose] def algOE {n : ℕ} (op : RigidSurfaceOpC n)
    (he : AllEvenConjRows op.fst) (ho : AllOddConjRows op.snd) : RigidSurfaceOpB n :=
  mapCBeo op he ho

/-- Algorithm $EO$: sends a rigid $B_n$ surface operator
$(\lambda'_{\mathrm{odd}}; \rho'_{\mathrm{even}})_B$ to the rigid $C_n$ surface operator
$(X_S\lambda'_{\mathrm{odd}}; Y_S^{-1}\rho'_{\mathrm{even}})_C$. Coincides with `mapCBeoInv`. -/
@[expose] def algEO {n : ℕ} (op : RigidSurfaceOpB n)
    (ho : AllOddConjRows op.fst) (he : AllEvenConjRows op.snd) : RigidSurfaceOpC n :=
  mapCBeoInv op ho he

/-- `algOE` preserves the symbol invariant. -/
theorem algOE_symbol_equiv {n : ℕ} (op : RigidSurfaceOpC n)
    (he : AllEvenConjRows op.fst) (ho : AllOddConjRows op.snd) :
    (algOE op he ho).symbol.Equiv op.symbol :=
  mapCBeo_symbol_equiv op he ho

/-- `algEO` preserves the symbol invariant. -/
theorem algEO_symbol_equiv {n : ℕ} (op : RigidSurfaceOpB n)
    (ho : AllOddConjRows op.fst) (he : AllEvenConjRows op.snd) :
    (algEO op ho he).symbol.Equiv op.symbol :=
  mapCBeoInv_symbol_equiv op ho he

/-- `algEO` is the exact left inverse of `algOE` on `(even, odd)` rigid $C_n$ operators. -/
theorem algEO_algOE {n : ℕ} (op : RigidSurfaceOpC n)
    (he : AllEvenConjRows op.fst) (ho : AllOddConjRows op.snd) :
    algEO (algOE op he ho) (mapXSInv_allOdd op.fst op.fst_rigid he)
      (mapYS_allEven op.snd op.snd_rigid ho) = op :=
  mapCBeoInv_mapCBeo op he ho

/-- `algOE` is the exact right inverse of `algEO` on `(odd, even)` rigid $B_n$ operators. -/
theorem algOE_algEO {n : ℕ} (op : RigidSurfaceOpB n)
    (ho : AllOddConjRows op.fst) (he : AllEvenConjRows op.snd) :
    algOE (algEO op ho he) (mapXS_allEven op.fst op.fst_rigid ho)
      (mapYSInv_allOdd op.snd op.snd_rigid he) = op :=
  mapCBeo_mapCBeoInv op ho he

/-- Pure-parity correspondence: on the subtypes
`PureC` ($(\lambda_{\mathrm{even}}; \rho_{\mathrm{odd}})_C$) and
`PureB` ($(\lambda'_{\mathrm{odd}}; \rho'_{\mathrm{even}})_B$), `algOE` and `algEO` form a
symbol-preserving bijection, inducing a 1-to-1 correspondence on symbol-preserving endomorphisms
within those pure-parity subtypes. -/
theorem fig_noto1_correspondence (n : ℕ) :
    let PureC := {op : RigidSurfaceOpC n // AllEvenConjRows op.fst ∧ AllOddConjRows op.snd}
    let PureB := {op : RigidSurfaceOpB n // AllOddConjRows op.fst ∧ AllEvenConjRows op.snd}
    let F : PureC → PureB := fun x ↦
      ⟨algOE x.1 x.2.1 x.2.2, mapXSInv_allOdd x.1.fst x.1.fst_rigid x.2.1,
        mapYS_allEven x.1.snd x.1.snd_rigid x.2.2⟩
    let G : PureB → PureC := fun y ↦
      ⟨algEO y.1 y.2.1 y.2.2, mapXS_allEven y.1.fst y.1.fst_rigid y.2.1,
        mapYSInv_allOdd y.1.snd y.1.snd_rigid y.2.2⟩
    (∀ x : PureC, G (F x) = x) ∧
    (∀ y : PureB, F (G y) = y) ∧
    (∀ x : PureC, (F x).1.symbol.Equiv x.1.symbol) ∧
    (∀ g : PureC → PureC,
      (∀ x, (g x).1.symbol.Equiv x.1.symbol) ↔
        (∀ y, (F (g (G y))).1.symbol.Equiv y.1.symbol)) := by
  dsimp only
  refine ⟨fun x ↦ Subtype.ext (algEO_algOE x.1 x.2.1 x.2.2),
    fun y ↦ Subtype.ext (algOE_algEO y.1 y.2.1 y.2.2),
    fun x ↦ algOE_symbol_equiv x.1 x.2.1 x.2.2,
    fun g ↦ ⟨fun hg y ↦ ?_, fun hg' x ↦ ?_⟩⟩
  · exact (algOE_symbol_equiv _ _ _).trans
      ((hg ⟨algEO y.1 y.2.1 y.2.2, mapXS_allEven y.1.fst y.1.fst_rigid y.2.1,
        mapYSInv_allOdd y.1.snd y.1.snd_rigid y.2.2⟩).trans (algEO_symbol_equiv y.1 y.2.1 y.2.2))
  · have h1 := hg' ⟨algOE x.1 x.2.1 x.2.2, mapXSInv_allOdd x.1.fst x.1.fst_rigid x.2.1,
      mapYS_allEven x.1.snd x.1.snd_rigid x.2.2⟩
    have hgx : (⟨algEO (algOE x.1 x.2.1 x.2.2) (mapXSInv_allOdd x.1.fst x.1.fst_rigid x.2.1)
          (mapYS_allEven x.1.snd x.1.snd_rigid x.2.2),
        mapXS_allEven (algOE x.1 x.2.1 x.2.2).fst (algOE x.1 x.2.1 x.2.2).fst_rigid
          (mapXSInv_allOdd x.1.fst x.1.fst_rigid x.2.1),
        mapYSInv_allOdd (algOE x.1 x.2.1 x.2.2).snd (algOE x.1 x.2.1 x.2.2).snd_rigid
          (mapYS_allEven x.1.snd x.1.snd_rigid x.2.2)⟩ :
        {op : RigidSurfaceOpC n // AllEvenConjRows op.fst ∧ AllOddConjRows op.snd}) = x :=
      Subtype.ext (algEO_algOE x.1 x.2.1 x.2.2)
    rw [hgx] at h1
    exact (algOE_symbol_equiv (g x).1 (g x).2.1 (g x).2.2).symm.trans
      (h1.trans (algOE_symbol_equiv x.1 x.2.1 x.2.2))

/-! ### 2. $D_n$ self-duality map $\mathbb{1}$ -/

/-- The identity $S$-duality map $\mathbb{1} : (\lambda, \rho)_D \mapsto (\lambda, \rho)_D$ on
rigid semisimple $D_n$ surface operators, preserving rigidity, dimension, and symbol. -/
@[expose] def mapDId {n : ℕ} (op : RigidSurfaceOpD n) : RigidSurfaceOpD n := op

theorem mapDId_symbol_and_dim {n : ℕ} (op : RigidSurfaceOpD n) :
    (mapDId op).symbol.Equiv op.symbol ∧ (mapDId op).dim = op.dim :=
  ⟨ClassicalSymbol.equiv_refl _, rfl⟩

/-! ### 3. Classification of problematic surface operators -/

/-- Pure-parity pair predicate on `RigidSurfaceOpC n`: one factor has only even conjugate rows and
the other has only odd conjugate rows (the unordered domain of `CB_{eo}` / `OE`). -/
@[expose] def IsPureEvenOddC {n : ℕ} (op : RigidSurfaceOpC n) : Prop :=
  (AllEvenConjRows op.fst ∧ AllOddConjRows op.snd) ∨
    (AllOddConjRows op.fst ∧ AllEvenConjRows op.snd)

/-- Pure-parity pair predicate on `RigidSurfaceOpB n`: the $B$-factor has only odd conjugate rows
and the $D$-factor has only even conjugate rows (the domain of `EO`). -/
@[expose] def IsPureOddEvenB {n : ℕ} (op : RigidSurfaceOpB n) : Prop :=
  AllOddConjRows op.fst ∧ AllEvenConjRows op.snd

/-- Type `IC` predicate: rigid $C_n$ surface operator with $|L(\lambda) - L(\rho)| = 1$ that is
not a pure `(even, odd)` pair (so neither `CE`/`CO` nor `OE` applies). -/
@[expose] def IsTypeIC {n : ℕ} (op : RigidSurfaceOpC n) : Prop :=
  (partLength op.fst = partLength op.snd + 1 ∨ partLength op.snd = partLength op.fst + 1) ∧
    ¬ IsPureEvenOddC op

/-- Type `IB` predicate: rigid $B_n$ surface operator (at rank $n \ge 1$) with
$|L(\lambda) - L(\rho)| = 1$ that is not a pure `(odd, even)` pair (so neither `BO`/`BE` nor
`EO` applies). -/
@[expose] def IsTypeIB {n : ℕ} (op : RigidSurfaceOpB n) : Prop :=
  ¬ (conjRows op.fst = [1] ∧ conjRows op.snd = []) ∧
  (partLength op.fst = partLength op.snd + 1 ∨ partLength op.snd = partLength op.fst + 1) ∧
    ¬ IsPureOddEvenB op

/-- Type `IIC` predicate: rigid $C_n$ surface operator in the pure `(even, odd)` class (domain of
`OE`). -/
@[expose] def IsTypeIIC {n : ℕ} (op : RigidSurfaceOpC n) : Prop :=
  IsPureEvenOddC op

/-- Type `IIB` predicate: rigid $B_n$ surface operator in the pure `(odd, even)` class (domain of
`EO`). -/
@[expose] def IsTypeIIB {n : ℕ} (op : RigidSurfaceOpB n) : Prop :=
  IsPureOddEvenB op

/-! ### 4. Computable exact enumeration of rigid conjugate-row lists and surface operators -/

/-- Generates all strictly decreasing lists of positive natural numbers summing to `s` with all
entries `≤ maxVal` (in decreasing head order). -/
@[expose] def enumStrictDec : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | _ + 1, 0 => []
  | s + 1, m + 1 =>
    let withHead :=
      if m + 1 ≤ s + 1 then (enumStrictDec (s + 1 - (m + 1)) m).map ((m + 1) :: ·) else []
    withHead ++ enumStrictDec (s + 1) m

theorem mem_enumStrictDec_iff {s m : ℕ} {r : List ℕ} :
    r ∈ enumStrictDec s m ↔
      r.sum = s ∧ (∀ x ∈ r, 0 < x ∧ x ≤ m) ∧ r.IsChain (· > ·) := by
  induction s, m using enumStrictDec.induct generalizing r with
  | case1 m =>
    simp only [enumStrictDec, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, by simp, by simp⟩
    · rintro ⟨hsum, hpos, _⟩
      cases r with
      | nil => rfl
      | cons a t =>
        have ha : 0 < a := (hpos a (by simp)).1
        simp only [List.sum_cons] at hsum; omega
  | case2 s =>
    simp only [enumStrictDec, List.not_mem_nil, false_iff]
    rintro ⟨hsum, hpos, _⟩
    cases r with
    | nil => simp at hsum
    | cons a t =>
      have := hpos a (by simp); omega
  | case3 s m ih1 ih2 =>
    simp only [enumStrictDec, List.mem_append]
    constructor
    · intro h
      rcases h with h1 | h2
      · split_ifs at h1 with hle
        · rcases List.mem_map.mp h1 with ⟨t, ht, rfl⟩
          rcases ih1.mp ht with ⟨htsum, htbd, htch⟩
          refine ⟨by simp [List.sum_cons]; omega, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hxt
            · omega
            · have := htbd x hxt; omega
          · cases t with
            | nil => simp
            | cons y ys =>
              rw [List.isChain_cons_cons]
              have := htbd y (by simp)
              exact ⟨by omega, htch⟩
        · simp at h1
      · rcases ih2.mp h2 with ⟨hsum, hbd, hch⟩
        exact ⟨hsum, fun x hx ↦ by have := hbd x hx; omega, hch⟩
    · rintro ⟨hsum, hbd, hch⟩
      cases r with
      | nil => simp at hsum
      | cons a t =>
        have ha := hbd a (by simp)
        by_cases ham : a = m + 1
        · subst ham
          left
          have hle : m + 1 ≤ s + 1 := by simp only [List.sum_cons] at hsum; omega
          rw [ite_eq_left hle]
          refine List.mem_map.mpr ⟨t, ih1.mpr ⟨?_, ?_, (List.isChain_cons.mp hch).2⟩, rfl⟩
          · simp only [List.sum_cons] at hsum; omega
          · intro x hx
            have hxb := hbd x (by simp [hx])
            have hax : m + 1 > x := by
              have hrel := List.isChain_iff_pairwise.mp hch
              exact (List.pairwise_cons.mp hrel).1 x hx
            omega
        · right
          refine ih2.mpr ⟨hsum, ?_, hch⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hxt
          · omega
          · have hxb := hbd x (by simp [hxt])
            have hax : a > x := by
              have hrel := List.isChain_iff_pairwise.mp hch
              exact (List.pairwise_cons.mp hrel).1 x hxt
            omega

theorem enumStrictDec_nodup (s m : ℕ) : (enumStrictDec s m).Nodup := by
  induction s, m using enumStrictDec.induct with
  | case1 m => simp [enumStrictDec]
  | case2 s => simp [enumStrictDec]
  | case3 s m ih1 ih2 =>
    simp only [enumStrictDec, List.nodup_append]
    refine ⟨?_, ih2, ?_⟩
    · split_ifs with hle
      · exact ih1.map (fun a b h ↦ (List.cons.inj h).2)
      · exact List.nodup_nil
    · intro r hr1 r' hr2 heq
      subst heq
      split_ifs at hr1 with hle
      · rcases List.mem_map.mp hr1 with ⟨t, _, rfl⟩
        have hbd := (mem_enumStrictDec_iff.mp hr2).2.1 (m + 1) (by simp)
        omega
      · simp at hr1

/-- Decidable check for `IsRigidRowsC` (bounded by list length). -/
@[expose] def isRigidRowsCBool (r : List ℕ) : Bool :=
  (List.range (r.length / 2 + 1)).all fun j ↦
    (r.getD (2 * j) 0 % 2 == r.getD (2 * j + 1) 0 % 2) &&
      (r.getD (2 * j + 1) 0 - r.getD (2 * j + 2) 0 != 2)

/-- Decidable check for `IsRigidRowsB` (bounded by list length). -/
@[expose] def isRigidRowsBBool (r : List ℕ) : Bool :=
  (r.getD 0 0 % 2 == 1) &&
  (List.range (r.length / 2 + 1)).all fun j ↦
    (r.getD (2 * j + 1) 0 % 2 == r.getD (2 * j + 2) 0 % 2) &&
      (r.getD (2 * j) 0 - r.getD (2 * j + 1) 0 != 2)

/-- Decidable check for `IsRigidRowsD` (bounded by list length). -/
@[expose] def isRigidRowsDBool (r : List ℕ) : Bool :=
  (r.getD 0 0 % 2 == 0) &&
  (List.range (r.length / 2 + 1)).all fun j ↦
    (r.getD (2 * j + 1) 0 % 2 == r.getD (2 * j + 2) 0 % 2) &&
      (r.getD (2 * j) 0 - r.getD (2 * j + 1) 0 != 2)

theorem isRigidRowsCBool_iff {r : List ℕ} (hpos : ∀ x ∈ r, 0 < x) (hch : r.IsChain (· > ·)) :
    isRigidRowsCBool r = true ↔ IsRigidRowsC r := by
  simp only [isRigidRowsCBool, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · intro h
    refine ⟨hpos, hch, fun j ↦ ?_, fun j ↦ ?_⟩
    · by_cases hj : j < r.length / 2 + 1
      · exact (h j hj).1
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    · by_cases hj : j < r.length / 2 + 1
      · exact (h j hj).2
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]; omega
  · intro h j _
    exact ⟨h.2.2.1 j, h.2.2.2 j⟩

theorem isRigidRowsBBool_iff {r : List ℕ} (hpos : ∀ x ∈ r, 0 < x) (hch : r.IsChain (· > ·)) :
    isRigidRowsBBool r = true ↔ IsRigidRowsB r := by
  simp only [isRigidRowsBBool, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨hodd, h⟩
    refine ⟨hpos, hch, Nat.odd_iff.mpr hodd, fun j ↦ ?_, fun j ↦ ?_⟩
    · by_cases hj : j < r.length / 2 + 1
      · exact (h j hj).1
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    · by_cases hj : j < r.length / 2 + 1
      · exact (h j hj).2
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]; omega
  · intro h
    exact ⟨Nat.odd_iff.mp h.2.2.1, fun j _ ↦ ⟨h.2.2.2.1 j, h.2.2.2.2 j⟩⟩

theorem isRigidRowsDBool_iff {r : List ℕ} (hpos : ∀ x ∈ r, 0 < x) (hch : r.IsChain (· > ·)) :
    isRigidRowsDBool r = true ↔ IsRigidRowsD r := by
  simp only [isRigidRowsDBool, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨hev, h⟩
    refine ⟨hpos, hch, Nat.even_iff.mpr hev, fun j ↦ ?_, fun j ↦ ?_⟩
    · by_cases hj : j < r.length / 2 + 1
      · exact (h j hj).1
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    · by_cases hj : j < r.length / 2 + 1
      · exact (h j hj).2
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]; omega
  · intro h
    exact ⟨Nat.even_iff.mp h.2.2.1, fun j _ ↦ ⟨h.2.2.2.1 j, h.2.2.2.2 j⟩⟩

/-- Exact list of all rigid $B_k$ conjugate-row lists of sum `2 * k + 1`. -/
@[expose] def enumRigidRowsB (k : ℕ) : List (List ℕ) :=
  (enumStrictDec (2 * k + 1) (2 * k + 1)).filter isRigidRowsBBool

/-- Exact list of all rigid $C_k$ conjugate-row lists of sum `2 * k`. -/
@[expose] def enumRigidRowsC (k : ℕ) : List (List ℕ) :=
  (enumStrictDec (2 * k) (2 * k)).filter isRigidRowsCBool

/-- Exact list of all rigid $D_k$ conjugate-row lists of sum `2 * k`. -/
@[expose] def enumRigidRowsD (k : ℕ) : List (List ℕ) :=
  (enumStrictDec (2 * k) (2 * k)).filter isRigidRowsDBool

private lemma mem_le_sum_of_mem {r : List ℕ} {x : ℕ} (hx : x ∈ r) : x ≤ r.sum :=
  List.le_sum_of_mem hx

theorem mem_enumRigidRowsB_iff {k : ℕ} {r : List ℕ} :
    r ∈ enumRigidRowsB k ↔ r.sum = 2 * k + 1 ∧ IsRigidRowsB r := by
  simp only [enumRigidRowsB, List.mem_filter, mem_enumStrictDec_iff]
  constructor
  · rintro ⟨⟨hsum, hbd, hch⟩, hbool⟩
    exact ⟨hsum, (isRigidRowsBBool_iff (fun x hx ↦ (hbd x hx).1) hch).mp hbool⟩
  · rintro ⟨hsum, hrig⟩
    refine ⟨⟨hsum, fun x hx ↦ ⟨hrig.1 x hx, hsum ▸ mem_le_sum_of_mem hx⟩, hrig.2.1⟩,
      (isRigidRowsBBool_iff hrig.1 hrig.2.1).mpr hrig⟩

theorem mem_enumRigidRowsC_iff {k : ℕ} {r : List ℕ} :
    r ∈ enumRigidRowsC k ↔ r.sum = 2 * k ∧ IsRigidRowsC r := by
  simp only [enumRigidRowsC, List.mem_filter, mem_enumStrictDec_iff]
  constructor
  · rintro ⟨⟨hsum, hbd, hch⟩, hbool⟩
    exact ⟨hsum, (isRigidRowsCBool_iff (fun x hx ↦ (hbd x hx).1) hch).mp hbool⟩
  · rintro ⟨hsum, hrig⟩
    refine ⟨⟨hsum, fun x hx ↦ ⟨hrig.1 x hx, hsum ▸ mem_le_sum_of_mem hx⟩, hrig.2.1⟩,
      (isRigidRowsCBool_iff hrig.1 hrig.2.1).mpr hrig⟩

theorem mem_enumRigidRowsD_iff {k : ℕ} {r : List ℕ} :
    r ∈ enumRigidRowsD k ↔ r.sum = 2 * k ∧ IsRigidRowsD r := by
  simp only [enumRigidRowsD, List.mem_filter, mem_enumStrictDec_iff]
  constructor
  · rintro ⟨⟨hsum, hbd, hch⟩, hbool⟩
    exact ⟨hsum, (isRigidRowsDBool_iff (fun x hx ↦ (hbd x hx).1) hch).mp hbool⟩
  · rintro ⟨hsum, hrig⟩
    refine ⟨⟨hsum, fun x hx ↦ ⟨hrig.1 x hx, hsum ▸ mem_le_sum_of_mem hx⟩, hrig.2.1⟩,
      (isRigidRowsDBool_iff hrig.1 hrig.2.1).mpr hrig⟩

/-- Lexicographic `≤` on `List ℕ` as a computable `Bool` predicate, used to pick a unique
canonical representative for each unordered pair `{r₁, r₂}` of $C_n$ conjugate-row lists. -/
@[expose] def listNatLE : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: t₁, b :: t₂ => if a < b then true else if b < a then false else listNatLE t₁ t₂

theorem listNatLE_total (l₁ l₂ : List ℕ) :
    listNatLE l₁ l₂ = true ∨ listNatLE l₂ l₁ = true := by
  induction l₁ generalizing l₂ with
  | nil => left; rfl
  | cons a t₁ ih =>
    cases l₂ with
    | nil => right; rfl
    | cons b t₂ =>
      simp only [listNatLE]
      by_cases h1 : a < b
      · left; simp [h1]
      · by_cases h2 : b < a
        · right; simp [h2]
        · have hab : a = b := by omega
          subst hab
          simp only [lt_self_iff_false, ↓reduceIte]
          exact ih t₂

theorem listNatLE_antisymm {l₁ l₂ : List ℕ}
    (h1 : listNatLE l₁ l₂ = true) (h2 : listNatLE l₂ l₁ = true) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => rfl | cons _ _ => simp [listNatLE] at h2
  | cons a t₁ ih =>
    cases l₂ with
    | nil => simp [listNatLE] at h1
    | cons b t₂ =>
      simp only [listNatLE] at h1 h2
      by_cases hab : a < b
      · have hba : ¬ b < a := by omega
        simp [hab, hba] at h2
      · by_cases hba : b < a
        · simp [hab, hba] at h1
        · have heq : a = b := by omega
          subst heq
          simp only [lt_self_iff_false, ↓reduceIte] at h1 h2
          exact congrArg (a :: ·) (ih h1 h2)

/-- Complete duplicate-free enumeration of all rigid $B_n$ surface operators `(rB, rD)` as
conjugate-row pairs. -/
@[expose] def enumRigidOpBRows (n : ℕ) : List (List ℕ × List ℕ) :=
  (List.range (n + 1)).flatMap fun k ↦
    (enumRigidRowsB k).flatMap fun rB ↦
      (enumRigidRowsD (n - k)).map fun rD ↦ (rB, rD)

/-- Complete duplicate-free enumeration of all **unordered** rigid $C_n$ surface operators
`{r₁, r₂}` as canonical conjugate-row pairs `(r₁, r₂)` with `listNatLE r₁ r₂ = true`. -/
@[expose] def enumRigidOpCRows (n : ℕ) : List (List ℕ × List ℕ) :=
  (List.range (n + 1)).flatMap fun k ↦
    (enumRigidRowsC k).flatMap fun r₁ ↦
      ((enumRigidRowsC (n - k)).filter fun r₂ ↦ listNatLE r₁ r₂).map fun r₂ ↦ (r₁, r₂)

theorem mem_enumRigidOpBRows_iff {n : ℕ} {p : List ℕ × List ℕ} :
    p ∈ enumRigidOpBRows n ↔
      ∃ k ≤ n, p.1.sum = 2 * k + 1 ∧ p.2.sum = 2 * (n - k) ∧
        IsRigidRowsB p.1 ∧ IsRigidRowsD p.2 := by
  simp only [enumRigidOpBRows, List.mem_flatMap, List.mem_range, List.mem_map,
    mem_enumRigidRowsB_iff, mem_enumRigidRowsD_iff]
  constructor
  · rintro ⟨k, hk, rB, ⟨hsB, hrB⟩, rD, ⟨hsD, hrD⟩, rfl⟩
    exact ⟨k, by omega, hsB, hsD, hrB, hrD⟩
  · rintro ⟨k, hk, hsB, hsD, hrB, hrD⟩
    exact ⟨k, by omega, p.1, ⟨hsB, hrB⟩, p.2, ⟨hsD, hrD⟩, rfl⟩

theorem mem_enumRigidOpCRows_iff {n : ℕ} {p : List ℕ × List ℕ} :
    p ∈ enumRigidOpCRows n ↔
      (∃ k ≤ n, p.1.sum = 2 * k ∧ p.2.sum = 2 * (n - k) ∧
        IsRigidRowsC p.1 ∧ IsRigidRowsC p.2) ∧ listNatLE p.1 p.2 = true := by
  simp only [enumRigidOpCRows, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    mem_enumRigidRowsC_iff]
  constructor
  · rintro ⟨k, hk, r₁, ⟨hs1, hr1⟩, r₂, ⟨⟨hs2, hr2⟩, hle⟩, rfl⟩
    exact ⟨⟨k, by omega, hs1, hs2, hr1, hr2⟩, hle⟩
  · rintro ⟨⟨k, hk, hs1, hs2, hr1, hr2⟩, hle⟩
    exact ⟨k, by omega, p.1, ⟨hs1, hr1⟩, p.2, ⟨⟨hs2, hr2⟩, hle⟩, rfl⟩

/-- Every `op : RigidSurfaceOpB n` appears in `enumRigidOpBRows n` via its conjugate-row pair. -/
theorem conjRows_mem_enumRigidOpBRows {n : ℕ} (op : RigidSurfaceOpB n) :
    (conjRows op.fst, conjRows op.snd) ∈ enumRigidOpBRows n :=
  mem_enumRigidOpBRows_iff.mpr
    ⟨op.k, op.hk, conjRows_sum op.fst, conjRows_sum op.snd,
      isRigidRowsB_of_partition op.fst_rigid, isRigidRowsD_of_partition op.snd_rigid⟩

/-- Every `op : RigidSurfaceOpC n` (or its `swap`) appears in `enumRigidOpCRows n` via its
conjugate-row pair. -/
theorem conjRows_mem_enumRigidOpCRows_or_swap {n : ℕ} (op : RigidSurfaceOpC n) :
    (conjRows op.fst, conjRows op.snd) ∈ enumRigidOpCRows n ∨
      (conjRows op.snd, conjRows op.fst) ∈ enumRigidOpCRows n := by
  rcases listNatLE_total (conjRows op.fst) (conjRows op.snd) with h | h
  · left
    exact mem_enumRigidOpCRows_iff.mpr
      ⟨⟨op.k, op.hk, conjRows_sum op.fst, conjRows_sum op.snd,
        isRigidRowsC_of_partition op.fst_rigid, isRigidRowsC_of_partition op.snd_rigid⟩, h⟩
  · right
    have hk : op.k ≤ n := op.hk
    exact mem_enumRigidOpCRows_iff.mpr
      ⟨⟨n - op.k, Nat.sub_le n op.k, conjRows_sum op.snd,
        by rw [conjRows_sum op.fst, Nat.sub_sub_self hk],
        isRigidRowsC_of_partition op.snd_rigid, isRigidRowsC_of_partition op.fst_rigid⟩, h⟩

theorem enumRigidOpBRows_nodup (n : ℕ) : (enumRigidOpBRows n).Nodup := by
  rw [enumRigidOpBRows, List.nodup_flatMap]
  refine ⟨fun k _ ↦ ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun rB _ ↦ ((enumStrictDec_nodup _ _).filter _).map
      (fun a b h ↦ (Prod.mk.inj h).2), ?_⟩
    exact ((enumStrictDec_nodup _ _).filter _).imp fun hne p hp1 hp2 ↦ by
      rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  · exact (List.nodup_range (n := n + 1)).imp fun {k₁ k₂} hne p hp1 hp2 ↦ by
      rcases List.mem_flatMap.mp hp1 with ⟨rB1, hrB1, hp1'⟩
      rcases List.mem_map.mp hp1' with ⟨_, _, rfl⟩
      rcases List.mem_flatMap.mp hp2 with ⟨rB2, hrB2, hp2'⟩
      rcases List.mem_map.mp hp2' with ⟨_, _, heq⟩
      have hsum1 := (mem_enumRigidRowsB_iff.mp hrB1).1
      have hsum2 := (mem_enumRigidRowsB_iff.mp hrB2).1
      have hrb : rB2 = rB1 := (Prod.mk.inj heq).1
      rw [hrb] at hsum2
      exact hne (by omega)

theorem enumRigidOpCRows_nodup (n : ℕ) : (enumRigidOpCRows n).Nodup := by
  rw [enumRigidOpCRows, List.nodup_flatMap]
  refine ⟨fun k _ ↦ ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun r₁ _ ↦ (((enumStrictDec_nodup _ _).filter _).filter _).map
      (fun a b h ↦ (Prod.mk.inj h).2), ?_⟩
    exact ((enumStrictDec_nodup _ _).filter _).imp fun hne p hp1 hp2 ↦ by
      rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  · exact (List.nodup_range (n := n + 1)).imp fun {k₁ k₂} hne p hp1 hp2 ↦ by
      rcases List.mem_flatMap.mp hp1 with ⟨r1, hr1, hp1'⟩
      rcases List.mem_map.mp hp1' with ⟨_, _, rfl⟩
      rcases List.mem_flatMap.mp hp2 with ⟨r2, hr2, hp2'⟩
      rcases List.mem_map.mp hp2' with ⟨_, _, heq⟩
      have hsum1 := (mem_enumRigidRowsC_iff.mp hr1).1
      have hsum2 := (mem_enumRigidRowsC_iff.mp hr2).1
      have hreq : r2 = r1 := (Prod.mk.inj heq).1
      rw [hreq] at hsum2
      exact hne (by omega)

/-- Exact count of rigid $B_n$ and unordered rigid $C_n$ surface operators for ranks
$n = 1, 2, 3, 4, 5, 6$, establishing the excess sequence `#B_n - #C_n = 0, 0, 0, 1, 2, 4`
(the exponents `9, 11, 13` in $q^9 + 2q^{11} + 4q^{13} + \cdots$ equal the $B_n$ partition size
$2n + 1$, rather than the Lie algebra rank $n$). -/
theorem excess_counts_rank_1_to_6 :
    ((enumRigidOpBRows 1).length, (enumRigidOpCRows 1).length) = (1, 1) ∧
    ((enumRigidOpBRows 2).length, (enumRigidOpCRows 2).length) = (3, 3) ∧
    ((enumRigidOpBRows 3).length, (enumRigidOpCRows 3).length) = (4, 4) ∧
    ((enumRigidOpBRows 4).length, (enumRigidOpCRows 4).length) = (9, 8) ∧
    ((enumRigidOpBRows 5).length, (enumRigidOpCRows 5).length) = (14, 12) ∧
    ((enumRigidOpBRows 6).length, (enumRigidOpCRows 6).length) = (24, 20) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ### 5. Normalized symbol helper and genuine unmatched witnesses -/

/-- Normalized symbol `(top, bot)` of a $B_n$ conjugate-row pair `(rB, rD)` as a pair of lists
(with kernel-reducible `DecidableEq`). -/
@[expose] def normSymbolPairB (p : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let s := (symbolFromConjRows .B p.1 + symbolFromConjRows .D p.2).normalize
  (s.top, s.bot)

/-- Normalized symbol `(top, bot)` of a $C_n$ conjugate-row pair `(r₁, r₂)` as a pair of lists
(with kernel-reducible `DecidableEq`). -/
@[expose] def normSymbolPairC (p : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let s := (symbolFromConjRows .C p.1 + symbolFromConjRows .C p.2).normalize
  (s.top, s.bot)

theorem rigidSurfaceOpB_norm_pair_eq {n : ℕ} (op : RigidSurfaceOpB n) :
    (op.symbol.normalize.top, op.symbol.normalize.bot) =
      normSymbolPairB (conjRows op.fst, conjRows op.snd) := by
  have h : op.symbol.normalize =
      (symbolFromConjRows .B (conjRows op.fst) +
        symbolFromConjRows .D (conjRows op.snd)).normalize :=
    op.symbol_equiv_conjRows
  exact Prod.ext (congrArg ClassicalSymbol.top h) (congrArg ClassicalSymbol.bot h)

theorem rigidSurfaceOpC_norm_pair_eq {n : ℕ} (op : RigidSurfaceOpC n) :
    (op.symbol.normalize.top, op.symbol.normalize.bot) =
      normSymbolPairC (conjRows op.fst, conjRows op.snd) := by
  have h : op.symbol.normalize =
      (symbolFromConjRows .C (conjRows op.fst) +
        symbolFromConjRows .C (conjRows op.snd)).normalize :=
    op.symbol_equiv_conjRows
  exact Prod.ext (congrArg ClassicalSymbol.top h) (congrArg ClassicalSymbol.bot h)

theorem normSymbolPairC_swap (r₁ r₂ : List ℕ) :
    normSymbolPairC (r₂, r₁) = normSymbolPairC (r₁, r₂) := by
  simp only [normSymbolPairC, ClassicalSymbol.add_comm]

theorem classicalSymbol_eq_of_pair {s : ClassicalSymbol} {a b : List ℕ}
    (h : (s.top, s.bot) = (a, b)) : s = ⟨a, b⟩ := by
  cases s; cases h; rfl

/-- Computes the odd-part count directly from a conjugate-row list `r`. -/
@[expose] def oddPartCountRows (r : List ℕ) : ℕ :=
  (List.range r.length).foldl (fun acc i ↦
    if i % 2 = 0 then acc + (r.getD i 0 - r.getD (i + 1) 0) else acc) 0

theorem oddPartCount_eq_oddPartCountRows {N : ℕ} (μ : N.Partition) :
    oddPartCount μ = oddPartCountRows (conjRows μ) := by
  rw [oddPartCount_eq_sum_odd_mults, oddPartCountRows]
  have hgen : ∀ (k acc : ℕ),
      (List.range k).foldl (fun a i ↦
        if i % 2 = 0 then a + ((conjRows μ).getD i 0 - (conjRows μ).getD (i + 1) 0) else a) acc =
      acc + (Finset.range k).sum fun i ↦
        if i % 2 = 0 then conjRow μ i - conjRow μ (i + 1) else 0 := by
    intro k
    induction k with
    | zero => intro acc; simp
    | succ k ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.sum_range_succ]
      simp only [conjRow_def]
      split_ifs <;> omega
  simpa using (hgen (conjRows μ).length 0).symm

/-- Genuine unmatched Type `IB` witness at rank $n = 4$: the rigid $B_4$ surface operator
$(2^2 1;\, 1^4)_B$ (conjugate rows `([3, 2], [4])`, symbol `⟨[1, 1], [2]⟩`) satisfies `IsTypeIB`
and has no rigid $C_4$ surface operator with equivalent symbol. -/
theorem exists_unmatched_typeIB_rank4 :
    ∃ op : RigidSurfaceOpB 4,
      conjRows op.fst = [3, 2] ∧
      conjRows op.snd = [4] ∧
      IsTypeIB op ∧
      op.symbol.normalize = ⟨[1, 1], [2]⟩ ∧
      ∀ opC : RigidSurfaceOpC 4, ¬ opC.symbol.Equiv op.symbol := by
  have hrB : IsRigidRowsB [3, 2] :=
    (isRigidRowsBBool_iff (by decide) (by decide)).mp (by decide)
  have hrD : IsRigidRowsD [4] :=
    (isRigidRowsDBool_iff (by decide) (by decide)).mp (by decide)
  let op : RigidSurfaceOpB 4 :=
    { k := 2
      hk := by decide
      fst := ofConjRows [3, 2] rfl
      snd := ofConjRows [4] rfl
      fst_rigid := isRigidTypeB_ofConjRows _ hrB.1 rfl hrB.2.1 hrB.2.2.1 hrB.2.2.2.1 hrB.2.2.2.2
      snd_rigid := isRigidTypeD_ofConjRows _ hrD.1 rfl hrD.2.1 hrD.2.2.1 hrD.2.2.2.1 hrD.2.2.2.2 }
  have hcr1 : conjRows op.fst = [3, 2] :=
    conjRows_ofConjRows_of_pos _ hrB.1 (sortedGE_of_isChain_gt hrB.2.1) rfl
  have hcr2 : conjRows op.snd = [4] :=
    conjRows_ofConjRows_of_pos _ hrD.1 (sortedGE_of_isChain_gt hrD.2.1) rfl
  have hsym : op.symbol.normalize = ⟨[1, 1], [2]⟩ := by
    apply classicalSymbol_eq_of_pair
    rw [rigidSurfaceOpB_norm_pair_eq, hcr1, hcr2]; decide
  have hall : (enumRigidOpCRows 4).all (fun p ↦ normSymbolPairC p != ([1, 1], [2])) = true := by
    decide
  refine ⟨op, hcr1, hcr2, ?_, hsym, fun opC heq ↦ ?_⟩
  · refine ⟨?_, Or.inr (by simp [partLength_eq_conjRow_zero, conjRow_def, hcr1, hcr2]), ?_⟩
    · intro h12; have h1 := h12.1; rw [hcr1] at h1; cases h1
    · intro hpe
      have h2odd : Odd 2 := hpe.1 2 (by rw [hcr1]; simp)
      exact absurd h2odd (by decide)
  · have hnorm : normSymbolPairC (conjRows opC.fst, conjRows opC.snd) = ([1, 1], [2]) := by
      rw [← rigidSurfaceOpC_norm_pair_eq, show opC.symbol.normalize = op.symbol.normalize from heq,
        hsym]
    rcases conjRows_mem_enumRigidOpCRows_or_swap opC with hmem | hmem
    · have hne := List.all_eq_true.mp hall _ hmem
      simp [hnorm] at hne
    · have hne := List.all_eq_true.mp hall _ hmem
      rw [normSymbolPairC_swap] at hne
      simp [hnorm] at hne

/-- Type II mismatch witness at rank $n = 6$: there are two distinct rigid $B_6$ surface operators
with normalized symbol `⟨[1, 1, 1], [1, 2]⟩` — namely `([5], [6, 2])` (image of `algOE` on
`([4], [5, 3])`) and `([5, 2], [6])` (outside the pure `(odd, even)` class) — whereas
`([4], [5, 3])` is the unique unordered rigid $C_6$ surface operator with this symbol. -/
theorem fig_noto2_rank6_witness :
    ∃ (opC : RigidSurfaceOpC 6) (opB1 opB2 : RigidSurfaceOpB 6),
      conjRows opC.fst = [4] ∧ conjRows opC.snd = [5, 3] ∧
      IsPureEvenOddC opC ∧
      conjRows opB1.fst = [5] ∧ conjRows opB1.snd = [6, 2] ∧
      conjRows opB2.fst = [5, 2] ∧ conjRows opB2.snd = [6] ∧
      opB1 ≠ opB2 ∧
      IsPureOddEvenB opB1 ∧ ¬ IsPureOddEvenB opB2 ∧
      opC.symbol.normalize = ⟨[1, 1, 1], [1, 2]⟩ ∧
      opB1.symbol.Equiv opC.symbol ∧ opB2.symbol.Equiv opC.symbol ∧
      ∀ opC' : RigidSurfaceOpC 6, opC'.symbol.Equiv opC.symbol → opC'.UnorderedEquiv opC := by
  have hrC1 : IsRigidRowsC [4] := (isRigidRowsCBool_iff (by decide) (by decide)).mp (by decide)
  have hrC2 : IsRigidRowsC [5, 3] := (isRigidRowsCBool_iff (by decide) (by decide)).mp (by decide)
  have hrB1 : IsRigidRowsB [5] := (isRigidRowsBBool_iff (by decide) (by decide)).mp (by decide)
  have hrD1 : IsRigidRowsD [6, 2] := (isRigidRowsDBool_iff (by decide) (by decide)).mp (by decide)
  have hrB2 : IsRigidRowsB [5, 2] := (isRigidRowsBBool_iff (by decide) (by decide)).mp (by decide)
  have hrD2 : IsRigidRowsD [6] := (isRigidRowsDBool_iff (by decide) (by decide)).mp (by decide)
  let opC : RigidSurfaceOpC 6 :=
    { k := 2, hk := by decide
      fst := ofConjRows [4] rfl, snd := ofConjRows [5, 3] rfl
      fst_rigid := isRigidTypeC_ofConjRows _ hrC1.1 rfl hrC1.2.1 hrC1.2.2.1 hrC1.2.2.2
      snd_rigid := isRigidTypeC_ofConjRows _ hrC2.1 rfl hrC2.2.1 hrC2.2.2.1 hrC2.2.2.2 }
  let opB1 : RigidSurfaceOpB 6 :=
    { k := 2, hk := by decide
      fst := ofConjRows [5] rfl, snd := ofConjRows [6, 2] rfl
      fst_rigid := isRigidTypeB_ofConjRows _ hrB1.1 rfl hrB1.2.1 hrB1.2.2.1 hrB1.2.2.2.1
        hrB1.2.2.2.2
      snd_rigid := isRigidTypeD_ofConjRows _ hrD1.1 rfl hrD1.2.1 hrD1.2.2.1 hrD1.2.2.2.1
        hrD1.2.2.2.2 }
  let opB2 : RigidSurfaceOpB 6 :=
    { k := 3, hk := by decide
      fst := ofConjRows [5, 2] rfl, snd := ofConjRows [6] rfl
      fst_rigid := isRigidTypeB_ofConjRows _ hrB2.1 rfl hrB2.2.1 hrB2.2.2.1 hrB2.2.2.2.1
        hrB2.2.2.2.2
      snd_rigid := isRigidTypeD_ofConjRows _ hrD2.1 rfl hrD2.2.1 hrD2.2.2.1 hrD2.2.2.2.1
        hrD2.2.2.2.2 }
  have hC1 : conjRows opC.fst = [4] :=
    conjRows_ofConjRows_of_pos _ hrC1.1 (sortedGE_of_isChain_gt hrC1.2.1) rfl
  have hC2 : conjRows opC.snd = [5, 3] :=
    conjRows_ofConjRows_of_pos _ hrC2.1 (sortedGE_of_isChain_gt hrC2.2.1) rfl
  have hB1 : conjRows opB1.fst = [5] :=
    conjRows_ofConjRows_of_pos _ hrB1.1 (sortedGE_of_isChain_gt hrB1.2.1) rfl
  have hD1 : conjRows opB1.snd = [6, 2] :=
    conjRows_ofConjRows_of_pos _ hrD1.1 (sortedGE_of_isChain_gt hrD1.2.1) rfl
  have hB2 : conjRows opB2.fst = [5, 2] :=
    conjRows_ofConjRows_of_pos _ hrB2.1 (sortedGE_of_isChain_gt hrB2.2.1) rfl
  have hD2 : conjRows opB2.snd = [6] :=
    conjRows_ofConjRows_of_pos _ hrD2.1 (sortedGE_of_isChain_gt hrD2.2.1) rfl
  have hsymC : opC.symbol.normalize = ⟨[1, 1, 1], [1, 2]⟩ := by
    apply classicalSymbol_eq_of_pair; rw [rigidSurfaceOpC_norm_pair_eq, hC1, hC2]; decide
  have hsymB1 : opB1.symbol.normalize = ⟨[1, 1, 1], [1, 2]⟩ := by
    apply classicalSymbol_eq_of_pair; rw [rigidSurfaceOpB_norm_pair_eq, hB1, hD1]; decide
  have hsymB2 : opB2.symbol.normalize = ⟨[1, 1, 1], [1, 2]⟩ := by
    apply classicalSymbol_eq_of_pair; rw [rigidSurfaceOpB_norm_pair_eq, hB2, hD2]; decide
  have huniq : ((enumRigidOpCRows 6).filter fun p ↦
      normSymbolPairC p == ([1, 1, 1], [1, 2])) = [([4], [5, 3])] := by decide
  refine ⟨opC, opB1, opB2, hC1, hC2, ?_, hB1, hD1, hB2, hD2, ?_, ?_, ?_, hsymC, ?_, ?_, ?_⟩
  · left
    refine ⟨?_, ?_⟩
    · intro s hs; rw [hC1] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs; exact ⟨2, rfl⟩
    · intro s hs; rw [hC2] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
  · intro heq
    have hk : opB1.k = opB2.k := congrArg RigidSurfaceOpB.k heq
    norm_num [opB1, opB2] at hk
  · refine ⟨?_, ?_⟩
    · intro s hs; rw [hB1] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs; exact ⟨2, rfl⟩
    · intro s hs; rw [hD1] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨3, rfl⟩
      · exact ⟨1, rfl⟩
  · intro ⟨ho, _⟩
    exact absurd (ho 2 (by rw [hB2]; simp)) (by decide)
  · exact hsymB1.trans hsymC.symm
  · exact hsymB2.trans hsymC.symm
  · intro opC' heq
    have hnorm : normSymbolPairC (conjRows opC'.fst, conjRows opC'.snd) = ([1, 1, 1], [1, 2]) := by
      rw [← rigidSurfaceOpC_norm_pair_eq,
        show opC'.symbol.normalize = opC.symbol.normalize from heq, hsymC]
    rcases conjRows_mem_enumRigidOpCRows_or_swap opC' with hmem | hmem
    · have hmemf : (conjRows opC'.fst, conjRows opC'.snd) ∈
          (enumRigidOpCRows 6).filter (fun p ↦ normSymbolPairC p == ([1, 1, 1], [1, 2])) :=
        List.mem_filter.mpr ⟨hmem, by simp [hnorm]⟩
      rw [huniq, List.mem_singleton] at hmemf
      have h1 : conjRows opC'.fst = conjRows opC.fst := (Prod.mk.inj hmemf).1.trans hC1.symm
      have h2 : conjRows opC'.snd = conjRows opC.snd := (Prod.mk.inj hmemf).2.trans hC2.symm
      have hk : opC'.k = opC.k := by
        have s1 := conjRows_sum opC'.fst; have s2 := conjRows_sum opC.fst; rw [h1] at s1; omega
      left
      refine ⟨?_, ?_⟩
      · have hcast := eq_of_conjRows_eq (show conjRows (castPartition (congrArg (2 * ·) hk)
          opC'.fst) = conjRows opC.fst by simpa using h1)
        exact congrArg Nat.Partition.parts hcast
      · have hcast := eq_of_conjRows_eq (show conjRows (castPartition (congrArg (2 * ·)
          (congrArg (6 - ·) hk)) opC'.snd) = conjRows opC.snd by simpa using h2)
        exact congrArg Nat.Partition.parts hcast
    · have hmemf : (conjRows opC'.snd, conjRows opC'.fst) ∈
          (enumRigidOpCRows 6).filter (fun p ↦ normSymbolPairC p == ([1, 1, 1], [1, 2])) :=
        List.mem_filter.mpr ⟨hmem, by rw [normSymbolPairC_swap]; simp [hnorm]⟩
      rw [huniq, List.mem_singleton] at hmemf
      have h1 : conjRows opC'.snd = conjRows opC.fst := (Prod.mk.inj hmemf).1.trans hC1.symm
      have h2 : conjRows opC'.fst = conjRows opC.snd := (Prod.mk.inj hmemf).2.trans hC2.symm
      have hk1 : 6 - opC'.k = opC.k := by
        have s1 := conjRows_sum opC'.snd; have s2 := conjRows_sum opC.fst; rw [h1] at s1; omega
      have hk2 : opC'.k = 6 - opC.k := by
        have s1 := conjRows_sum opC'.fst; have s2 := conjRows_sum opC.snd; rw [h2] at s1; omega
      right
      refine ⟨?_, ?_⟩
      · have hcast := eq_of_conjRows_eq (show conjRows (castPartition (congrArg (2 * ·) hk2)
          opC'.fst) = conjRows opC.snd by simpa using h2)
        exact congrArg Nat.Partition.parts hcast
      · have hcast := eq_of_conjRows_eq (show conjRows (castPartition (congrArg (2 * ·) hk1)
          opC'.snd) = conjRows opC.fst by simpa using h1)
        exact congrArg Nat.Partition.parts hcast

/-! ### 6. Rank-7 counterexample showing Type `IC` and `IB` operators can share symbol and dim -/

/-- At rank $n = 7$, the rigid $C_7$ surface operator with conjugate rows `([4], [5, 3, 2])`
satisfies `IsTypeIC` and the rigid $B_7$ surface operator with conjugate rows `([5, 2], [6, 2])`
satisfies `IsTypeIB`, yet both share the exact same normalized symbol `⟨[1, 1, 1], [1, 3]⟩` and
complex dimension `74`. -/
theorem erratum1_typeIC_typeIB_have_dual_rank7 :
    ∃ (opC : RigidSurfaceOpC 7) (opB : RigidSurfaceOpB 7),
      conjRows opC.fst = [4] ∧ conjRows opC.snd = [5, 3, 2] ∧
      conjRows opB.fst = [5, 2] ∧ conjRows opB.snd = [6, 2] ∧
      IsTypeIC opC ∧ IsTypeIB opB ∧
      opC.symbol.Equiv opB.symbol ∧
      opC.symbol.normalize = ⟨[1, 1, 1], [1, 3]⟩ ∧
      opC.dim = 74 ∧ opB.dim = 74 := by
  have hrC1 : IsRigidRowsC [4] := (isRigidRowsCBool_iff (by decide) (by decide)).mp (by decide)
  have hrC2 : IsRigidRowsC [5, 3, 2] :=
    (isRigidRowsCBool_iff (by decide) (by decide)).mp (by decide)
  have hrB : IsRigidRowsB [5, 2] := (isRigidRowsBBool_iff (by decide) (by decide)).mp (by decide)
  have hrD : IsRigidRowsD [6, 2] := (isRigidRowsDBool_iff (by decide) (by decide)).mp (by decide)
  let opC : RigidSurfaceOpC 7 :=
    { k := 2, hk := by decide
      fst := ofConjRows [4] rfl, snd := ofConjRows [5, 3, 2] rfl
      fst_rigid := isRigidTypeC_ofConjRows _ hrC1.1 rfl hrC1.2.1 hrC1.2.2.1 hrC1.2.2.2
      snd_rigid := isRigidTypeC_ofConjRows _ hrC2.1 rfl hrC2.2.1 hrC2.2.2.1 hrC2.2.2.2 }
  let opB : RigidSurfaceOpB 7 :=
    { k := 3, hk := by decide
      fst := ofConjRows [5, 2] rfl, snd := ofConjRows [6, 2] rfl
      fst_rigid := isRigidTypeB_ofConjRows _ hrB.1 rfl hrB.2.1 hrB.2.2.1 hrB.2.2.2.1 hrB.2.2.2.2
      snd_rigid := isRigidTypeD_ofConjRows _ hrD.1 rfl hrD.2.1 hrD.2.2.1 hrD.2.2.2.1 hrD.2.2.2.2 }
  have hC1 : conjRows opC.fst = [4] :=
    conjRows_ofConjRows_of_pos _ hrC1.1 (sortedGE_of_isChain_gt hrC1.2.1) rfl
  have hC2 : conjRows opC.snd = [5, 3, 2] :=
    conjRows_ofConjRows_of_pos _ hrC2.1 (sortedGE_of_isChain_gt hrC2.2.1) rfl
  have hB : conjRows opB.fst = [5, 2] :=
    conjRows_ofConjRows_of_pos _ hrB.1 (sortedGE_of_isChain_gt hrB.2.1) rfl
  have hD : conjRows opB.snd = [6, 2] :=
    conjRows_ofConjRows_of_pos _ hrD.1 (sortedGE_of_isChain_gt hrD.2.1) rfl
  have hsymC : opC.symbol.normalize = ⟨[1, 1, 1], [1, 3]⟩ := by
    apply classicalSymbol_eq_of_pair; rw [rigidSurfaceOpC_norm_pair_eq, hC1, hC2]; decide
  have hsymB : opB.symbol.normalize = ⟨[1, 1, 1], [1, 3]⟩ := by
    apply classicalSymbol_eq_of_pair; rw [rigidSurfaceOpB_norm_pair_eq, hB, hD]; decide
  have hdimC : opC.dim = 74 := by
    rw [RigidSurfaceOpC.dim_def, sumSqConjRows_def, sumSqConjRows_def,
      oddPartCount_eq_oddPartCountRows, oddPartCount_eq_oddPartCountRows, hC1, hC2]
    have h1 : oddPartCountRows [4] = 4 := rfl
    have h2 : oddPartCountRows [5, 3, 2] = 4 := rfl
    rw [h1, h2]; norm_num
  have hdimB : opB.dim = 74 := by
    rw [RigidSurfaceOpB.dim_def, sumSqConjRows_def, sumSqConjRows_def,
      oddPartCount_eq_oddPartCountRows, oddPartCount_eq_oddPartCountRows, hB, hD]
    have h1 : oddPartCountRows [5, 2] = 3 := rfl
    have h2 : oddPartCountRows [6, 2] = 4 := rfl
    rw [h1, h2]; norm_num
  refine ⟨opC, opB, hC1, hC2, hB, hD, ?_, ?_, hsymC.trans hsymB.symm, hsymC, hdimC, hdimB⟩
  · refine ⟨Or.inr (by simp [partLength_eq_conjRow_zero, conjRow_def, hC1, hC2]), ?_⟩
    rintro (⟨_, ho⟩ | ⟨_, he⟩)
    · exact absurd (ho 2 (by rw [hC2]; simp)) (by decide)
    · exact absurd (he 5 (by rw [hC2]; simp)) (by decide)
  · refine ⟨?_, Or.inr (by simp [partLength_eq_conjRow_zero, conjRow_def, hB, hD]), ?_⟩
    · intro h12; have h1 := h12.1; rw [hB] at h1; cases h1
    · intro ⟨ho, _⟩; exact absurd (ho 2 (by rw [hB]; simp)) (by decide)

/-! ### 7. Genuine unmatched Type `IC` witness at rank $n = 10$ -/

/-- Genuine unmatched Type `IC` witness at rank $n = 10$: the rigid $C_{10}$ surface operator with
conjugate rows `([6, 4], [5, 3, 2])` (partitions $(2^4 1^2;\, 3^2 2 1^2)_C$, normalized symbol
`⟨[1, 2, 2], [1, 1, 3]⟩`) satisfies `IsTypeIC` and has no rigid $B_{10}$ surface operator with
equivalent symbol. -/
theorem exists_unmatched_typeIC_rank10 :
    ∃ opC : RigidSurfaceOpC 10,
      conjRows opC.fst = [6, 4] ∧
      conjRows opC.snd = [5, 3, 2] ∧
      IsTypeIC opC ∧
      opC.symbol.normalize = ⟨[1, 2, 2], [1, 1, 3]⟩ ∧
      ∀ opB : RigidSurfaceOpB 10, ¬ opB.symbol.Equiv opC.symbol := by
  have hrC1 : IsRigidRowsC [6, 4] :=
    (isRigidRowsCBool_iff (by decide) (by decide)).mp (by decide)
  have hrC2 : IsRigidRowsC [5, 3, 2] :=
    (isRigidRowsCBool_iff (by decide) (by decide)).mp (by decide)
  let opC : RigidSurfaceOpC 10 :=
    { k := 5, hk := by decide
      fst := ofConjRows [6, 4] rfl, snd := ofConjRows [5, 3, 2] rfl
      fst_rigid := isRigidTypeC_ofConjRows _ hrC1.1 rfl hrC1.2.1 hrC1.2.2.1 hrC1.2.2.2
      snd_rigid := isRigidTypeC_ofConjRows _ hrC2.1 rfl hrC2.2.1 hrC2.2.2.1 hrC2.2.2.2 }
  have hC1 : conjRows opC.fst = [6, 4] :=
    conjRows_ofConjRows_of_pos _ hrC1.1 (sortedGE_of_isChain_gt hrC1.2.1) rfl
  have hC2 : conjRows opC.snd = [5, 3, 2] :=
    conjRows_ofConjRows_of_pos _ hrC2.1 (sortedGE_of_isChain_gt hrC2.2.1) rfl
  have hsymC : opC.symbol.normalize = ⟨[1, 2, 2], [1, 1, 3]⟩ := by
    apply classicalSymbol_eq_of_pair; rw [rigidSurfaceOpC_norm_pair_eq, hC1, hC2]; decide
  have hall : (enumRigidOpBRows 10).all
      (fun p ↦ normSymbolPairB p != ([1, 2, 2], [1, 1, 3])) = true := by
    decide
  refine ⟨opC, hC1, hC2, ?_, hsymC, fun opB heq ↦ ?_⟩
  · refine ⟨Or.inl (by simp [partLength_eq_conjRow_zero, conjRow_def, hC1, hC2]), ?_⟩
    rintro (⟨_, ho⟩ | ⟨_, he⟩)
    · exact absurd (ho 2 (by rw [hC2]; simp)) (by decide)
    · exact absurd (he 5 (by rw [hC2]; simp)) (by decide)
  · have hnorm : normSymbolPairB (conjRows opB.fst, conjRows opB.snd) =
        ([1, 2, 2], [1, 1, 3]) := by
      rw [← rigidSurfaceOpB_norm_pair_eq, show opB.symbol.normalize = opC.symbol.normalize from heq,
        hsymC]
    have hne := List.all_eq_true.mp hall _ (conjRows_mem_enumRigidOpBRows opB)
    simp [hnorm] at hne

end Papers.arxiv_1711_03463
