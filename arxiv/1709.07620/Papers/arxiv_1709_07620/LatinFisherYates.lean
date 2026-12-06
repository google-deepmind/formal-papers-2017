module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Musheer Ahmad, Akshay Chopra, "Chaotic
   Dynamic S Boxes Based Substitution Approach for Digital Images", arXiv:1709.07620v1,
   https://arxiv.org/abs/1709.07620. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Fintype.Perm
public import PaperLib.Combinatorics.LatinSquare.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.BigOperators
import Papers.arxiv_1709_07620.ChaoticMaps

/-!
# Latin Squares, Fisher-Yates Shuffle, and Dynamic S-Boxes for `arXiv:1709.07620v1`

Formalization of Sections 3.4, 3.5, and 4.1 of Musheer Ahmad and Akshay Chopra,
*Chaotic Dynamic S Boxes Based Substitution Approach for Digital Images* (`arXiv:1709.07620v1`):

- **Section 3.4 (Keyed Latin Square)**: canonical `_root_.LatinSquare (Fin n)` alias
  `LatinSquare n` (`PaperLib.Combinatorics.LatinSquare.Basic`), cyclic and keyed constructions
  via `add` and `isotopicMap` including the 256-bit external-keyed `keyedLatinSquare256`,
  verification of the `5 × 5` example in Figure 1 (`paper.md`, lines 158–164), and 1D flattening
  for Step A.6.
- **Section 3.5 (Fisher-Yates / Durstenfeld Shuffle)**: exact downward-swap shuffle algorithm
  (`for i ← n downto 1`), permutation preservation, cardinality `n!`, bijectivity of
  `fisherYatesPerm : FisherYatesChoices n → Equiv.Perm (Fin n)`, and exact PMF uniformity
  ("all permutations of the array are equally likely", `paper.md`, line 172).
- **Section 4.1 (Dynamic S-Boxes Generation, Steps S.1–S.9)**: PWLCM-driven Fisher-Yates
  shuffling of `0..255` repeated `ξ` times and reshaped into a `16 × 16` table, plus the bank of
  `1000` dynamic S-boxes with `0.000223` initial-condition increment (`paper.md`, line 205),
  proved to yield valid bijective `8 × 8` S-boxes.

## Main definitions

- `Papers.arxiv_1709_07620.LatinSquare`: Latin square of order `n`.
- `Papers.arxiv_1709_07620.keyedLatinSquare`, `keyedLatinSquare256`: keyed Latin squares from
  permutation triples and from a 256-bit external key `K : BitVec 256`.
- `Papers.arxiv_1709_07620.figure1LatinSquare`: verified `5 × 5` Latin square from Figure 1.
- `Papers.arxiv_1709_07620.FisherYatesChoices`, `fisherYatesShuffle`, `fisherYatesPerm`:
  modern Durstenfeld / Fisher-Yates shuffle.
- `Papers.arxiv_1709_07620.dynamicSBox`, `dynamicSBoxBank`: Section 4.1 dynamic S-box generator.

## Main results

- `Papers.arxiv_1709_07620.fisherYatesPerm_bijective`: choice sequences biject with `S_n`.
- `Papers.arxiv_1709_07620.fisherYatesPerm_uniform`: uniform choices induce the uniform PMF on
  `Equiv.Perm (Fin n)`.
- `Papers.arxiv_1709_07620.dynamicSBox_bijective`, `dynamicSBoxBank_bijective`: every generated
  dynamic S-box (and all `1000` bank entries) is a bijection `Fin 16 × Fin 16 → BitVec 8`.
-/

public section

namespace Papers.arxiv_1709_07620

/-! ### Section 3.4: Keyed Latin Square -/

/-- A Latin square of order `n`: an `n × n` grid of symbols in `Fin n` such that every row and
every column is a bijection, instantiated via the canonical `PaperLib` carrier
`_root_.LatinSquare (Fin n)` (`paper.md`, Section 3.4). -/
abbrev LatinSquare (n : ℕ) : Type :=
  _root_.LatinSquare (Fin n)

/-- Entry in row `i` and column `j` of a Latin square of order `n`. -/
def LatinSquare.entry {n : ℕ} (L : LatinSquare n) (i j : Fin n) : Fin n :=
  L i j

/-- Every row of a Latin square is injective. -/
theorem LatinSquare.row_injective {n : ℕ} (L : LatinSquare n) (i : Fin n) :
    Function.Injective (LatinSquare.entry L i) :=
  (L.row_bijective i).injective

/-- Every column of a Latin square is injective. -/
theorem LatinSquare.col_injective {n : ℕ} (L : LatinSquare n) (j : Fin n) :
    Function.Injective (fun i ↦ LatinSquare.entry L i j) :=
  (L.col_bijective j).injective

/-- Row `i` of a Latin square viewed as a permutation of `Fin n`. -/
noncomputable def LatinSquare.rowPerm {n : ℕ} (L : LatinSquare n) (i : Fin n) :
    Equiv.Perm (Fin n) :=
  _root_.LatinSquare.rowEquiv L i

/-- Column `j` of a Latin square viewed as a permutation of `Fin n`. -/
noncomputable def LatinSquare.colPerm {n : ℕ} (L : LatinSquare n) (j : Fin n) :
    Equiv.Perm (Fin n) :=
  _root_.LatinSquare.colEquiv L j

/-- Transposing a Latin square yields a Latin square. -/
def LatinSquare.transpose {n : ℕ} (L : LatinSquare n) : LatinSquare n :=
  _root_.LatinSquare.transpose L

/-- Entry of the transposed Latin square. -/
@[simp]
theorem LatinSquare.transpose_entry {n : ℕ} (L : LatinSquare n) (i j : Fin n) :
    LatinSquare.entry (LatinSquare.transpose L) i j = LatinSquare.entry L j i := by
  rfl

/-- Transposition on Latin squares is an involution. -/
@[simp]
theorem LatinSquare.transpose_transpose {n : ℕ} (L : LatinSquare n) :
    LatinSquare.transpose (LatinSquare.transpose L) = L := by
  rfl

/-- Permuting rows, columns, and symbols preserves the Latin square property. -/
def LatinSquare.isotope {n : ℕ} (L : LatinSquare n) (σ τ π : Equiv.Perm (Fin n)) :
    LatinSquare n :=
  L.isotopicMap σ.symm τ.symm π

/-- Entry of an isotopic Latin square. -/
@[simp]
theorem LatinSquare.isotope_entry {n : ℕ} (L : LatinSquare n) (σ τ π : Equiv.Perm (Fin n))
    (i j : Fin n) :
    LatinSquare.entry (LatinSquare.isotope L σ τ π) i j =
      π (LatinSquare.entry L (σ i) (τ j)) := by
  rfl

/-- The canonical cyclic Latin square of order `n`, with `(i, j) ↦ (i + j) mod n`, built from
`_root_.LatinSquare.add (Fin (k + 1))` when `n = k + 1` (and the empty table when `n = 0`). -/
@[expose]
def cyclicLatinSquare : (n : ℕ) → LatinSquare n
  | 0 => ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
  | n + 1 => _root_.LatinSquare.add (Fin (n + 1))

/-- Entry formula for the canonical cyclic Latin square. -/
@[simp]
theorem cyclicLatinSquare_entry {n : ℕ} (i j : Fin n) :
    (cyclicLatinSquare n) i j =
      ⟨(i.val + j.val) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
        intro hn; subst hn; exact Fin.elim0 i))⟩ := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ k => rfl

/-- Keyed Latin square of order `n` obtained by applying key-derived row, column, and symbol
permutations `(σ, τ, π)` to `cyclicLatinSquare n` via `_root_.LatinSquare.isotopicMap`. -/
@[expose]
def keyedLatinSquare {n : ℕ} (σ τ π : Equiv.Perm (Fin n)) : LatinSquare n :=
  (cyclicLatinSquare n).isotopicMap σ.symm τ.symm π

/-- Extract the `m`-th byte (`0 ≤ m < 32`) of a 256-bit external key `K : BitVec 256`. -/
@[expose]
def keyByte256 (K : BitVec 256) (m : Fin 32) : BitVec 8 :=
  BitVec.ofNat 8 (K.toNat / 2 ^ (8 * m.val))

/-- Modular addition on `Fin 256`. -/
@[expose]
def addMod256 (b : ℕ) (x : Fin 256) : Fin 256 :=
  ⟨(x.val + b) % 256, Nat.mod_lt _ (by decide)⟩

/-- Modular subtraction on `Fin 256`. -/
@[expose]
def subMod256 (b : ℕ) (y : Fin 256) : Fin 256 :=
  ⟨(y.val + (256 - b % 256)) % 256, Nat.mod_lt _ (by decide)⟩

private theorem subMod256_addMod256 (b : ℕ) (x : Fin 256) :
    subMod256 b (addMod256 b x) = x := by
  ext
  simp only [subMod256, addMod256]
  omega

private theorem addMod256_subMod256 (b : ℕ) (y : Fin 256) :
    addMod256 b (subMod256 b y) = y := by
  ext
  simp only [subMod256, addMod256]
  omega

/-- Involutive 4-bit nibble swap on `Fin 256`. -/
@[expose]
def nibbleSwap256 (x : Fin 256) : Fin 256 :=
  ⟨(x.val % 16) * 16 + x.val / 16, by omega⟩

private theorem nibbleSwap256_invol (x : Fin 256) :
    nibbleSwap256 (nibbleSwap256 x) = x := by
  ext
  simp only [nibbleSwap256]
  omega

/-- 1-bit left circular rotation on `Fin 256`. -/
@[expose]
def rotLeft1Mod256 (x : Fin 256) : Fin 256 :=
  ⟨if x.val < 128 then x.val * 2 else (x.val - 128) * 2 + 1, by split_ifs <;> omega⟩

/-- 1-bit right circular rotation on `Fin 256`. -/
@[expose]
def rotRight1Mod256 (y : Fin 256) : Fin 256 :=
  ⟨if y.val % 2 = 0 then y.val / 2 else y.val / 2 + 128, by split_ifs <;> omega⟩

private theorem rotRight1Mod256_rotLeft1Mod256 (x : Fin 256) :
    rotRight1Mod256 (rotLeft1Mod256 x) = x := by
  ext
  simp only [rotRight1Mod256, rotLeft1Mod256]
  split_ifs <;> omega

private theorem rotLeft1Mod256_rotRight1Mod256 (y : Fin 256) :
    rotLeft1Mod256 (rotRight1Mod256 y) = y := by
  ext
  simp only [rotLeft1Mod256, rotRight1Mod256]
  split_ifs <;> omega

/-- Single forward nonlinear mixing round on `Fin 256` driven by a 32-bit key word `w` and
round salt `salt`. -/
@[expose]
def keyWordStep (salt w : ℕ) (x : Fin 256) : Fin 256 :=
  let b0 := w % 256
  let b1 := (w / 256) % 256
  let b2 := (w / 65536) % 256
  let b3 := (w / 16777216) % 256
  let x1 := nibbleSwap256 (addMod256 (b0 + salt) x)
  let x2 := rotLeft1Mod256 (addMod256 (b1 + 17) x1)
  let x3 := nibbleSwap256 (addMod256 (b2 + 53) x2)
  addMod256 (b3 + salt * 3 + 1) x3

/-- Exact inverse of `keyWordStep salt w` on `Fin 256`. -/
@[expose]
def keyWordStepInv (salt w : ℕ) (y : Fin 256) : Fin 256 :=
  let b0 := w % 256
  let b1 := (w / 256) % 256
  let b2 := (w / 65536) % 256
  let b3 := (w / 16777216) % 256
  let y3 := nibbleSwap256 (subMod256 (b3 + salt * 3 + 1) y)
  let y2 := rotRight1Mod256 (subMod256 (b2 + 53) y3)
  let y1 := nibbleSwap256 (subMod256 (b1 + 17) y2)
  subMod256 (b0 + salt) y1

private theorem keyWordStepInv_left (salt w : ℕ) (x : Fin 256) :
    keyWordStepInv salt w (keyWordStep salt w x) = x := by
  dsimp only [keyWordStepInv, keyWordStep]
  rw [subMod256_addMod256, nibbleSwap256_invol, subMod256_addMod256,
    rotRight1Mod256_rotLeft1Mod256, subMod256_addMod256, nibbleSwap256_invol, subMod256_addMod256]

private theorem keyWordStepInv_right (salt w : ℕ) (y : Fin 256) :
    keyWordStep salt w (keyWordStepInv salt w y) = y := by
  dsimp only [keyWordStepInv, keyWordStep]
  rw [addMod256_subMod256, nibbleSwap256_invol, addMod256_subMod256,
    rotLeft1Mod256_rotRight1Mod256, addMod256_subMod256, nibbleSwap256_invol, addMod256_subMod256]

/-- Iterated 8-word forward key-mixing loop on `Fin 256`. -/
@[expose]
def keyWordLoop (kNat salt : ℕ) : ℕ → Fin 256 → Fin 256
  | 0, x => x
  | k + 1, x =>
    let w := (kNat / 2 ^ (32 * k)) % 2 ^ 32
    keyWordLoop kNat salt k (keyWordStep (salt + k) w x)

/-- Iterated 8-word inverse key-mixing loop on `Fin 256`. -/
@[expose]
def keyWordInvLoop (kNat salt : ℕ) : ℕ → Fin 256 → Fin 256
  | 0, y => y
  | k + 1, y =>
    let w := (kNat / 2 ^ (32 * k)) % 2 ^ 32
    keyWordStepInv (salt + k) w (keyWordInvLoop kNat salt k y)

/-- Left-inverse property of the 8-word inverse key-mixing loop `keyWordInvLoop` with respect to
`keyWordLoop`. -/
theorem keyWordInvLoop_left (kNat salt : ℕ) :
    ∀ (k : ℕ) (x : Fin 256), keyWordInvLoop kNat salt k (keyWordLoop kNat salt k x) = x
  | 0, _ => rfl
  | k + 1, x => by
    simp only [keyWordLoop, keyWordInvLoop]
    rw [keyWordInvLoop_left kNat salt k, keyWordStepInv_left]

/-- Right-inverse property of the 8-word inverse key-mixing loop `keyWordInvLoop` with respect to
`keyWordLoop`. -/
theorem keyWordInvLoop_right (kNat salt : ℕ) :
    ∀ (k : ℕ) (y : Fin 256), keyWordLoop kNat salt k (keyWordInvLoop kNat salt k y) = y
  | 0, _ => rfl
  | k + 1, y => by
    simp only [keyWordLoop, keyWordInvLoop]
    rw [keyWordStepInv_right, keyWordInvLoop_right kNat salt k]

/-- Key-derived permutation of `Fin 256` induced by all 256 bits (8 32-bit words) of an
external key `K : BitVec 256` and a domain-separation tag `salt`. -/
@[expose]
def keyPerm256 (K : BitVec 256) (salt : BitVec 8) : Equiv.Perm (Fin 256) where
  toFun := keyWordLoop K.toNat salt.toNat 8
  invFun := keyWordInvLoop K.toNat salt.toNat 8
  left_inv := keyWordInvLoop_left K.toNat salt.toNat 8
  right_inv := keyWordInvLoop_right K.toNat salt.toNat 8

/-- Concrete `256 × 256` keyed Latin square generated from a 256-bit external key
`K : BitVec 256` (`paper.md`, Section 3.4, lines 154–155, and Section 4.2, Step A.6).
Applies three `K`-derived permutations `(σ_K, τ_K, π_K)` from all 256 bits of `K` to
`cyclicLatinSquare 256` (Section 3.4 adopts Wu et al. [9] by citation without reproducing its
internal bit-extraction formula; arbitrary `(σ, τ, π)` remain supported via `keyedLatinSquare`). -/
@[expose]
def keyedLatinSquare256 (K : BitVec 256) : LatinSquare 256 :=
  keyedLatinSquare (keyPerm256 K 0x1D#8) (keyPerm256 K 0x53#8) (keyPerm256 K 0xA7#8)

/-- Helper lemma evaluating `(keyedLatinSquare256 K) 0 0` from the three `keyPerm256` components. -/
theorem keyedLatinSquare256_entry_zero (K : BitVec 256) (s t p : Fin 256)
    (hs : keyPerm256 K 0x1D#8 0 = s) (ht : keyPerm256 K 0x53#8 0 = t)
    (hp : keyPerm256 K 0xA7#8 ⟨(s.val + t.val) % 256, Nat.mod_lt _ (by decide)⟩ = p) :
    (keyedLatinSquare256 K) 0 0 = p := by
  simp only [keyedLatinSquare256, keyedLatinSquare, _root_.LatinSquare.isotopicMap_apply,
    Equiv.symm_symm, cyclicLatinSquare_entry, hs, ht]
  exact hp

/-- Key-sensitivity witness: at the Section 5 external key (`paper.md`, line 251),
`keyedLatinSquare256 K` is distinct from both `cyclicLatinSquare 256` and
`keyedLatinSquare256 0#256`. -/
theorem keyedLatinSquare256_nontrivial :
    let K : BitVec 256 :=
      0x12A34F56E78D90C31B72AF4835DC0981237654CD185A3FEB01CAE7259018FD14#256
    keyedLatinSquare256 K ≠ cyclicLatinSquare 256 ∧
      keyedLatinSquare256 K ≠ keyedLatinSquare256 0#256 := by
  intro K
  have hK : (keyedLatinSquare256 K) 0 0 = 231 :=
    keyedLatinSquare256_entry_zero K 100 179 231 (by decide) (by decide) (by decide)
  have h0 : (keyedLatinSquare256 0#256) 0 0 = 179 :=
    keyedLatinSquare256_entry_zero 0#256 165 6 179 (by decide) (by decide) (by decide)
  constructor
  · intro h
    have h00 : (keyedLatinSquare256 K) 0 0 = (cyclicLatinSquare 256) 0 0 := by
      rw [h]
    rw [hK, cyclicLatinSquare_entry] at h00
    revert h00
    decide
  · intro h
    have h00 : (keyedLatinSquare256 K) 0 0 = (keyedLatinSquare256 0#256) 0 0 := by
      rw [h]
    rw [hK, h0] at h00
    revert h00
    decide

/-- Flattening a Latin square of order `n` into a 1D array of length `n * n` in row-major order
(`paper.md`, Section 4.2, Step A.6). -/
def LatinSquare.toFlat {n : ℕ} (L : LatinSquare n) (idx : Fin (n * n)) : Fin n :=
  let p := finProdFinEquiv.symm idx
  L p.1 p.2

/-- Converting a flattened `256 × 256` Latin square entry to an 8-bit pixel value (`BitVec 8`). -/
def LatinSquare.toFlatByte (L : LatinSquare 256) (idx : Fin (256 * 256)) : BitVec 8 :=
  BitVec.ofNat 8 (LatinSquare.toFlat L idx).val

/-- Raw grid of Figure 1 (`paper.md`, Section 3.4, lines 158–164). -/
private def figure1Entry : Fin 5 → Fin 5 → Fin 5
  | 0, 0 => 2 | 0, 1 => 0 | 0, 2 => 4 | 0, 3 => 1 | 0, 4 => 3
  | 1, 0 => 3 | 1, 1 => 2 | 1, 2 => 1 | 1, 3 => 4 | 1, 4 => 0
  | 2, 0 => 1 | 2, 1 => 4 | 2, 2 => 0 | 2, 3 => 3 | 2, 4 => 2
  | 3, 0 => 4 | 3, 1 => 3 | 3, 2 => 2 | 3, 3 => 0 | 3, 4 => 1
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 3 | 4, 3 => 2 | 4, 4 => 4

/-- Verification that Figure 1 (`paper.md`, Section 3.4, lines 158–164) is a `5 × 5` Latin
square. -/
def figure1LatinSquare : LatinSquare 5 where
  toFun := figure1Entry
  row_bijective i := by
    refine (Finite.injective_iff_bijective).mp ?_
    have hall : ∀ a b : Fin 5, figure1Entry i a = figure1Entry i b → a = b := by
      revert i; decide
    exact hall
  col_bijective j := by
    refine (Finite.injective_iff_bijective).mp ?_
    have hall : ∀ a b : Fin 5, figure1Entry a j = figure1Entry b j → a = b := by
      revert j; decide
    exact hall

/-! ### Section 3.5: Fisher-Yates (Durstenfeld) Shuffle -/

/-- Space of choice sequences for the modern Fisher-Yates shuffle on `n` elements: for each
0-based index `i : Fin n`, a random index `j i ∈ {0, …, i}` (`1 ≤ j ≤ i` in 1-based indexing,
`paper.md`, Section 3.5, lines 176–179). -/
abbrev FisherYatesChoices (n : ℕ) : Type :=
  (i : Fin n) → Fin (i.val + 1)

/-- Downward swap loop of the modern Fisher-Yates shuffle (`for i ← k downto 1`, exchanging
`S[j]` and `S[i]`, `paper.md`, Section 3.5, lines 176–179). -/
def fisherYatesLoop {α : Type*} {n : ℕ} (j : FisherYatesChoices n) :
    (k : ℕ) → k ≤ n → (Fin n → α) → (Fin n → α)
  | 0, _, arr => arr
  | k + 1, hk, arr =>
    let idx : Fin n := ⟨k, hk⟩
    let jIdx : Fin n := ⟨(j idx).val, Nat.lt_of_lt_of_le (j idx).isLt hk⟩
    fisherYatesLoop j k (Nat.le_of_succ_le hk) (arr ∘ Equiv.swap idx jIdx)

/-- The modern Fisher-Yates shuffle applied to an array `arr : Fin n → α` using choice sequence
`j : FisherYatesChoices n` (`paper.md`, Section 3.5). -/
def fisherYatesShuffle {α : Type*} {n : ℕ} (j : FisherYatesChoices n) (arr : Fin n → α) :
    Fin n → α :=
  fisherYatesLoop j n le_rfl arr

/-- Auxiliary partial permutation accumulated by the first `k` downward Fisher-Yates swaps. -/
private def fisherYatesPermAux {n : ℕ} (j : FisherYatesChoices n) :
    (k : ℕ) → k ≤ n → Equiv.Perm (Fin n)
  | 0, _ => Equiv.refl (Fin n)
  | k + 1, hk =>
    let idx : Fin n := ⟨k, hk⟩
    let jIdx : Fin n := ⟨(j idx).val, Nat.lt_of_lt_of_le (j idx).isLt hk⟩
    Equiv.swap idx jIdx * fisherYatesPermAux j k (Nat.le_of_succ_le hk)

/-- The permutation of `Fin n` induced by Fisher-Yates choice sequence `j`. -/
def fisherYatesPerm {n : ℕ} (j : FisherYatesChoices n) : Equiv.Perm (Fin n) :=
  fisherYatesPermAux j n le_rfl

private theorem fisherYatesLoop_eq_comp {α : Type*} {n : ℕ} (j : FisherYatesChoices n) :
    ∀ (k : ℕ) (hk : k ≤ n) (arr : Fin n → α),
      fisherYatesLoop j k hk arr = arr ∘ fisherYatesPermAux j k hk
  | 0, _, _ => rfl
  | k + 1, hk, arr => by
    simp only [fisherYatesLoop, fisherYatesPermAux]
    rw [fisherYatesLoop_eq_comp j k (Nat.le_of_succ_le hk)]
    rfl

/-- Applying the Fisher-Yates shuffle to `arr` is precomposition with `fisherYatesPerm j`. -/
theorem fisherYatesShuffle_eq_comp {α : Type*} {n : ℕ} (j : FisherYatesChoices n)
    (arr : Fin n → α) : fisherYatesShuffle j arr = arr ∘ fisherYatesPerm j :=
  fisherYatesLoop_eq_comp j n le_rfl arr

/-- Fisher-Yates shuffling preserves bijectivity of an array. -/
theorem fisherYatesShuffle_bijective {α : Type*} {n : ℕ} (j : FisherYatesChoices n)
    {arr : Fin n → α} (harr : Function.Bijective arr) :
    Function.Bijective (fisherYatesShuffle j arr) := by
  rw [fisherYatesShuffle_eq_comp]
  exact harr.comp (fisherYatesPerm j).bijective

private theorem fisherYatesPermAux_fix_ge {n : ℕ} (j : FisherYatesChoices n) :
    ∀ (k : ℕ) (hk : k ≤ n) (m : Fin n), k ≤ m.val → fisherYatesPermAux j k hk m = m
  | 0, _, _, _ => rfl
  | k + 1, hk, m, hm => by
    simp only [fisherYatesPermAux, Equiv.Perm.mul_apply]
    have hfix : fisherYatesPermAux j k (Nat.le_of_succ_le hk) m = m :=
      fisherYatesPermAux_fix_ge j k (Nat.le_of_succ_le hk) m (Nat.le_of_succ_le hm)
    rw [hfix]
    have hne1 : m ≠ ⟨k, hk⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only at hv; omega
    have hne2 : m ≠ ⟨(j ⟨k, hk⟩).val, Nat.lt_of_lt_of_le (j ⟨k, hk⟩).isLt hk⟩ := fun h ↦ by
      have hv := congrArg Fin.val h
      have hlt := (j ⟨k, hk⟩).isLt
      dsimp only at hv hlt
      omega
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne2

private theorem fisherYatesPermAux_apply_last {n : ℕ} (j : FisherYatesChoices n) (k : ℕ)
    (hk : k + 1 ≤ n) :
    (fisherYatesPermAux j (k + 1) hk ⟨k, hk⟩).val = (j ⟨k, hk⟩).val := by
  simp only [fisherYatesPermAux, Equiv.Perm.mul_apply]
  rw [fisherYatesPermAux_fix_ge j k (Nat.le_of_succ_le hk) ⟨k, hk⟩ le_rfl,
    Equiv.swap_apply_left]

private theorem fisherYatesPermAux_injective {n : ℕ} {j₁ j₂ : FisherYatesChoices n} :
    ∀ (k : ℕ) (hk : k ≤ n),
      fisherYatesPermAux j₁ k hk = fisherYatesPermAux j₂ k hk →
      ∀ i : Fin n, i.val < k → j₁ i = j₂ i
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hk, heq, i, hi => by
    have hlast_val : (j₁ ⟨k, hk⟩).val = (j₂ ⟨k, hk⟩).val := by
      rw [← fisherYatesPermAux_apply_last j₁ k hk, ← fisherYatesPermAux_apply_last j₂ k hk, heq]
    have hlast : j₁ ⟨k, hk⟩ = j₂ ⟨k, hk⟩ := Fin.ext hlast_val
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hkeq
    · have hswap : fisherYatesPermAux j₁ k (Nat.le_of_succ_le hk) =
          fisherYatesPermAux j₂ k (Nat.le_of_succ_le hk) := by
        simp only [fisherYatesPermAux, hlast] at heq
        exact mul_left_cancel heq
      exact fisherYatesPermAux_injective k (Nat.le_of_succ_le hk) hswap i hlt
    · have hi_eq : i = ⟨k, hk⟩ := Fin.ext hkeq
      rw [hi_eq, hlast]

/-- There are exactly `n!` Fisher-Yates choice sequences on `n` elements. -/
theorem card_fisherYatesChoices (n : ℕ) :
    Fintype.card (FisherYatesChoices n) = Nat.factorial n := by
  simp only [FisherYatesChoices, Fintype.card_pi, Fintype.card_fin]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, Fin.val_last, Nat.factorial_succ, mul_comm]
    simpa [Fin.val_castSucc] using congrArg (· * (m + 1)) ih

/-- The Fisher-Yates choice-to-permutation map is a bijection onto `Equiv.Perm (Fin n)`
(`paper.md`, Section 3.5). -/
theorem fisherYatesPerm_bijective (n : ℕ) :
    Function.Bijective (fisherYatesPerm (n := n)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro j₁ j₂ h
    funext i
    exact fisherYatesPermAux_injective n le_rfl h i i.isLt
  · rw [card_fisherYatesChoices, Fintype.card_perm, Fintype.card_fin]

/-- Evenhandedness (uniformity) of the modern Fisher-Yates shuffle (`paper.md`, Section 3.5,
line 172): sampling the choice sequence uniformly at random produces the uniform distribution over
all `n!` permutations in `Equiv.Perm (Fin n)`. -/
theorem fisherYatesPerm_uniform (n : ℕ) :
    (Cslib.Probability.PMF.uniformOfFintype (FisherYatesChoices n)).map
      (fisherYatesPerm (n := n)) =
      Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) :=
  Cslib.Probability.PMF.uniformOfFintype_map_equiv
    (Equiv.ofBijective (fisherYatesPerm (n := n)) (fisherYatesPerm_bijective n))

/-! ### Section 4.1: Dynamic S-Boxes Generation (Steps S.1–S.9) -/

/-- Step S.5 index extraction: given chaotic state `x` and remaining length `k > 0`, extract
`⌊x · 10¹⁰⌋ mod k ∈ Fin k` (corresponding to `m = ⌊x · 10¹⁰⌋ mod k + 1 ∈ {1, …, k}` in 1-based
indexing, `paper.md`, Section 4.1, Step S.5). -/
noncomputable def extractShuffleIndex (x : ℝ) (k : ℕ) (hk : 0 < k) : Fin k :=
  ⟨Nat.floor (x * (10 : ℝ) ^ 10) % k, Nat.mod_lt _ hk⟩

/-- Recursive core of Steps S.3–S.7: runs `cnt` from `1` up to `255` (`k = 256 - cnt + 1` from
`256` down to `2`), iterating `step`, extracting `m ∈ Fin k`, and exchanging positions `k - 1`
and `m`. -/
noncomputable def dynamicSBoxPassAux (step : ℝ → ℝ) :
    (k : ℕ) → k ≤ 256 → ℝ → (Fin 256 → BitVec 8) → ℝ × (Fin 256 → BitVec 8)
  | 0, _, x, arr => (x, arr)
  | 1, _, x, arr => (x, arr)
  | k + 2, hk, x, arr =>
    let x' := step x
    let m : Fin (k + 2) := extractShuffleIndex x' (k + 2) (Nat.succ_pos _)
    let idx : Fin 256 := ⟨k + 1, hk⟩
    let mIdx : Fin 256 := ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk⟩
    dynamicSBoxPassAux step (k + 1) (Nat.le_of_succ_le hk) x' (arr ∘ Equiv.swap idx mIdx)

/-- One complete Fisher-Yates pass over the 256-byte array driven by chaotic map `step`
(`paper.md`, Section 4.1, Steps S.3–S.7). -/
noncomputable def dynamicSBoxPass (step : ℝ → ℝ) (x : ℝ) (arr : Fin 256 → BitVec 8) :
    ℝ × (Fin 256 → BitVec 8) :=
  dynamicSBoxPassAux step 256 le_rfl x arr

/-- Step S.8: re-apply the chaotic Fisher-Yates shuffle pass `xi` times. -/
noncomputable def dynamicSBoxPasses (step : ℝ → ℝ) :
    ℕ → ℝ → (Fin 256 → BitVec 8) → ℝ × (Fin 256 → BitVec 8)
  | 0, x, arr => (x, arr)
  | xi + 1, x, arr =>
    let res := dynamicSBoxPass step x arr
    dynamicSBoxPasses step xi res.1 res.2

/-- Step S.1 initial ascending array `0, 1, …, 255` as 8-bit values. -/
def initialSBoxArray : Fin 256 → BitVec 8 :=
  fun i ↦ BitVec.ofNat 8 i.val

/-- The initial ascending byte array `0..255` is bijective. -/
theorem initialSBoxArray_bijective : Function.Bijective initialSBoxArray := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro i j h
    have hv : (BitVec.ofNat 8 i.val).toNat = (BitVec.ofNat 8 j.val).toNat :=
      congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hv
    exact Fin.ext hv
  · rw [Fintype.card_fin, ← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]
    decide

/-- Steps S.1–S.9: generate a `16 × 16` dynamic S-box by iterating `step` for `N₀` transient steps,
applying `xi` chaotic Fisher-Yates shuffle passes to `0..255`, and reshaping to a `16 × 16`
table (`paper.md`, Section 4.1). -/
noncomputable def dynamicSBox (step : ℝ → ℝ) (x0 : ℝ) (N0 xi : ℕ) :
    Fin 16 → Fin 16 → BitVec 8 :=
  let xTransient := step^[N0] x0
  let shuffled := (dynamicSBoxPasses step xi xTransient initialSBoxArray).2
  fun r c ↦ shuffled (finProdFinEquiv (r, c))

/-- The bank of `1000` dynamic S-boxes generated via PWLCM by incrementing `y(0)` by `0.000223`
for each S-box (`paper.md`, Section 4.1, line 205). -/
noncomputable def dynamicSBoxBank (p y0 : ℝ) (N0 xi : ℕ) (k : Fin 1000) :
    Fin 16 → Fin 16 → BitVec 8 :=
  dynamicSBox (pwlcmStep p) (y0 + (k.val : ℝ) * (223 / 1000000)) N0 xi

private theorem dynamicSBoxPassAux_bijective (step : ℝ → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ 256) (x : ℝ) {arr : Fin 256 → BitVec 8},
      Function.Bijective arr → Function.Bijective (dynamicSBoxPassAux step k hk x arr).2
  | 0, _, _, _, harr => harr
  | 1, _, _, _, harr => harr
  | k + 2, hk, x, arr, harr => by
    simp only [dynamicSBoxPassAux]
    exact dynamicSBoxPassAux_bijective step (k + 1) (Nat.le_of_succ_le hk) _
      (harr.comp (Equiv.swap _ _).bijective)

/-- One chaotic Fisher-Yates pass preserves bijectivity of the 256-byte S-box array. -/
theorem dynamicSBoxPass_bijective (step : ℝ → ℝ) (x : ℝ) {arr : Fin 256 → BitVec 8}
    (harr : Function.Bijective arr) :
    Function.Bijective (dynamicSBoxPass step x arr).2 :=
  dynamicSBoxPassAux_bijective step 256 le_rfl x harr

/-- Repeating `xi` chaotic Fisher-Yates passes preserves bijectivity of the 256-byte S-box array. -/
theorem dynamicSBoxPasses_bijective (step : ℝ → ℝ) (xi : ℕ) (x : ℝ) {arr : Fin 256 → BitVec 8}
    (harr : Function.Bijective arr) :
    Function.Bijective (dynamicSBoxPasses step xi x arr).2 := by
  induction xi generalizing x arr with
  | zero => exact harr
  | succ m ih =>
    simp only [dynamicSBoxPasses]
    exact ih _ (dynamicSBoxPass_bijective step x harr)

/-- Every dynamic S-box generated by Steps S.1–S.9 is a bijection `Fin 16 × Fin 16 → BitVec 8`
(containing all 256 byte values exactly once, `paper.md`, Section 4.1). -/
theorem dynamicSBox_bijective (step : ℝ → ℝ) (x0 : ℝ) (N0 xi : ℕ) :
    Function.Bijective (fun rc : Fin 16 × Fin 16 ↦ dynamicSBox step x0 N0 xi rc.1 rc.2) := by
  have hshuf : Function.Bijective
      (dynamicSBoxPasses step xi (step^[N0] x0) initialSBoxArray).2 :=
    dynamicSBoxPasses_bijective step xi _ initialSBoxArray_bijective
  exact hshuf.comp finProdFinEquiv.bijective

/-- Every S-box in the 1000-element dynamic S-box bank (`paper.md`, Section 4.1, line 205) is a
bijection `Fin 16 × Fin 16 → BitVec 8`. -/
theorem dynamicSBoxBank_bijective (p y0 : ℝ) (N0 xi : ℕ) (k : Fin 1000) :
    Function.Bijective (fun rc : Fin 16 × Fin 16 ↦
      dynamicSBoxBank p y0 N0 xi k rc.1 rc.2) :=
  dynamicSBox_bijective _ _ N0 xi

end Papers.arxiv_1709_07620
