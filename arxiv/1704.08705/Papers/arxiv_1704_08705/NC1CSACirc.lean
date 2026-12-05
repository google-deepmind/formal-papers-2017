module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moses Ganardi, Markus Lohrey, "A universal
   tree balancing theorem", arXiv:1704.08705, https://arxiv.org/abs/1704.08705. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1704_08705.NC1Adder
public import Papers.arxiv_1704_08705.CSALeafFO

/-!
# DLOGTIME-Uniform `NC¹` 4-to-2 CSA Tree Circuit Structure and Gate-Kind Uniformity

Defines the pure 4-to-2 carry-save adder binary-heap semantics (`csaNodePair`, `csaNodePair_sum`,
`csaNodePair_root_sum`), the `BoolNC1Circuit` construction (`csaCirc`) with unified acyclicity
proof, and the FO-uniform `kindFormula` and `inputFormula` specifications used by `NC1CSA`.
-/

public section

namespace Papers.arxiv_1704_08705

open Cslib.Logic.FO.Ordered (lexEquiv lexRank)

/-! ### Pure 4-to-2 CSA heap semantics and exact sum invariant -/

/-- Recursive pair `(s, cOut)` of bit streams produced by a binary heap of 4-to-2 carry-save adders
at height `h` above the `2 ^ L` leaves (`h = 0` at leaves `2 ^ L ≤ r < 2 ^ (L + 1)`). -/
@[expose] def csaNodePair (L : ℕ) (f : ℕ → Bool) : ℕ → ℕ → (ℕ → Bool) × (ℕ → Bool)
  | 0, r => (fun j => if j = 0 then f (r - 2 ^ L) else false, fun _ => false)
  | h + 1, r =>
      let ab := csaNodePair L f h (2 * r)
      let cd := csaNodePair L f h (2 * r + 1)
      let u := fun j => faSum (ab.1 j) (ab.2 j) (cd.1 j)
      let v := fun j => faCarry (ab.1 j) (ab.2 j) (cd.1 j)
      let vPrev := fun j => if j = 0 then false else v (j - 1)
      let s := fun j => faSum (u j) (cd.2 j) (vPrev j)
      let w := fun j => faCarry (u j) (cd.2 j) (vPrev j)
      let cOut := fun j => if j = 0 then false else w (j - 1)
      (s, cOut)

theorem csaNodePair_zero (L : ℕ) (f : ℕ → Bool) (r : ℕ) :
    csaNodePair L f 0 r = (fun j => if j = 0 then f (r - 2 ^ L) else false, fun _ => false) := by
  rfl

theorem csaNodePair_succ (L : ℕ) (f : ℕ → Bool) (h r : ℕ) :
    csaNodePair L f (h + 1) r =
      let ab := csaNodePair L f h (2 * r)
      let cd := csaNodePair L f h (2 * r + 1)
      let u := fun j => faSum (ab.1 j) (ab.2 j) (cd.1 j)
      let v := fun j => faCarry (ab.1 j) (ab.2 j) (cd.1 j)
      let vPrev := fun j => if j = 0 then false else v (j - 1)
      let s := fun j => faSum (u j) (cd.2 j) (vPrev j)
      let w := fun j => faCarry (u j) (cd.2 j) (vPrev j)
      let cOut := fun j => if j = 0 then false else w (j - 1)
      (s, cOut) := by rfl

private theorem bitStreamVal_single_bit (b : Bool) (W : ℕ) (hW : 1 ≤ W) :
    bitStreamVal (fun j => if j = 0 then b else false) W = boolToNat b := by
  cases W with
  | zero => omega
  | succ k =>
      induction k with
      | zero => rw [bitStreamVal_succ_boolToNat, bitStreamVal_zero]; simp
      | succ k ih => rw [bitStreamVal_succ_boolToNat, ih (by omega)]; simp [boolToNat_eq]

private theorem bitStreamVal_false (W : ℕ) : bitStreamVal (fun _ => false) W = 0 := by
  induction W with
  | zero => exact bitStreamVal_zero _
  | succ k ih => rw [bitStreamVal_succ_boolToNat, ih]; simp [boolToNat_eq]

private theorem sum_Ico_boolToNat_le (f : ℕ → Bool) (a b : ℕ) :
    (∑ idx ∈ Finset.Ico a b, boolToNat (f idx)) ≤ b - a := by
  calc (∑ idx ∈ Finset.Ico a b, boolToNat (f idx))
      ≤ ∑ _idx ∈ Finset.Ico a b, 1 := Finset.sum_le_sum fun i _ => by cases f i <;> decide
    _ = b - a := by simp

/-- Every node at height `h ≤ L` in the 4-to-2 CSA heap produces two `(L + 1)`-bit streams whose
sum equals the exact count of `true` leaves in its subtree. -/
theorem csaNodePair_sum (L : ℕ) (f : ℕ → Bool) :
    ∀ (h : ℕ), h ≤ L → ∀ r : ℕ, 2 ^ (L - h) ≤ r → r < 2 ^ (L - h + 1) →
      bitStreamVal (csaNodePair L f h r).1 (L + 1) +
        bitStreamVal (csaNodePair L f h r).2 (L + 1) =
      ∑ idx ∈ Finset.Ico (r * 2 ^ h - 2 ^ L) ((r + 1) * 2 ^ h - 2 ^ L), boolToNat (f idx)
  | 0, _, r, hlo, _ => by
      simp only [csaNodePair, pow_zero, mul_one, Nat.sub_zero] at hlo ⊢
      rw [bitStreamVal_single_bit _ (L + 1) (by omega), bitStreamVal_false, add_zero]
      have heq : r + 1 - 2 ^ L = (r - 2 ^ L) + 1 := by omega
      rw [heq, Nat.Ico_succ_singleton, Finset.sum_singleton]
  | h + 1, hh, r, hlo, hhi => by
      have hLh : L - (h + 1) + 1 = L - h := by omega
      have h2lo : 2 ^ (L - h) ≤ 2 * r := by rw [← hLh, pow_succ, mul_comm]; omega
      have h2hi : 2 * r + 1 < 2 ^ (L - h + 1) := by
        have : 2 ^ (L - h + 1) = 2 * 2 ^ (L - (h + 1) + 1) := by rw [hLh, pow_succ, mul_comm]
        omega
      have ihL := csaNodePair_sum L f h (by omega) (2 * r) h2lo (by omega)
      have ihR := csaNodePair_sum L f h (by omega) (2 * r + 1) (by omega) h2hi
      have hmid1 : 2 * r * 2 ^ h = r * 2 ^ (h + 1) := by rw [pow_succ]; ring
      have hmid2 : (2 * r + 1) * 2 ^ h = r * 2 ^ (h + 1) + 2 ^ h := by rw [pow_succ]; ring
      have hmid3 : (2 * r + 1 + 1) * 2 ^ h = (r + 1) * 2 ^ (h + 1) := by rw [pow_succ]; ring
      have hmid4 : (r + 1) * 2 ^ (h + 1) = r * 2 ^ (h + 1) + 2 ^ h + 2 ^ h := by
        rw [pow_succ]; ring
      have hgeL : 2 ^ L ≤ r * 2 ^ (h + 1) := by
        calc 2 ^ L = 2 ^ (L - (h + 1)) * 2 ^ (h + 1) := by rw [← pow_add, Nat.sub_add_cancel hh]
          _ ≤ r * 2 ^ (h + 1) := Nat.mul_le_mul_right _ hlo
      have hleL : 2 ^ (h + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hh
      have hsub : ∀ a b c : ℕ, (a + b - c) - (a - c) ≤ b := fun _ _ _ => by omega
      have hbdL : (∑ idx ∈ Finset.Ico (2 * r * 2 ^ h - 2 ^ L) ((2 * r + 1) * 2 ^ h - 2 ^ L),
          boolToNat (f idx)) ≤ 2 ^ h := by
        refine le_trans (sum_Ico_boolToNat_le f _ _) ?_
        rw [hmid1, hmid2]; exact hsub _ _ _
      have hbdR : (∑ idx ∈ Finset.Ico ((2 * r + 1) * 2 ^ h - 2 ^ L)
          ((2 * r + 1 + 1) * 2 ^ h - 2 ^ L), boolToNat (f idx)) ≤ 2 ^ h := by
        refine le_trans (sum_Ico_boolToNat_le f _ _) ?_
        rw [hmid2, hmid3, hmid4]; exact hsub _ _ _
      have hbd : bitStreamVal (csaNodePair L f h (2 * r)).1 (L + 1) +
          bitStreamVal (csaNodePair L f h (2 * r)).2 (L + 1) +
          bitStreamVal (csaNodePair L f h (2 * r + 1)).1 (L + 1) +
          bitStreamVal (csaNodePair L f h (2 * r + 1)).2 (L + 1) < 2 ^ (L + 1) := by
        rw [pow_succ]
        have hpos : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by decide)
        have h2h : 2 ^ h + 2 ^ h = 2 ^ (h + 1) := by rw [pow_succ]; ring
        omega
      have hcsa := csa4to2_sum (csaNodePair L f h (2 * r)).1 (csaNodePair L f h (2 * r)).2
        (csaNodePair L f h (2 * r + 1)).1 (csaNodePair L f h (2 * r + 1)).2 hbd
      dsimp only [csaNodePair]
      rw [hcsa]
      have hsum_eq :
          bitStreamVal (csaNodePair L f h (2 * r)).1 (L + 1) +
          bitStreamVal (csaNodePair L f h (2 * r)).2 (L + 1) +
          bitStreamVal (csaNodePair L f h (2 * r + 1)).1 (L + 1) +
          bitStreamVal (csaNodePair L f h (2 * r + 1)).2 (L + 1) =
          (bitStreamVal (csaNodePair L f h (2 * r)).1 (L + 1) +
            bitStreamVal (csaNodePair L f h (2 * r)).2 (L + 1)) +
          (bitStreamVal (csaNodePair L f h (2 * r + 1)).1 (L + 1) +
            bitStreamVal (csaNodePair L f h (2 * r + 1)).2 (L + 1)) := by ring
      rw [hsum_eq, ihL, ihR, hmid1, hmid2, hmid3]
      rw [Finset.sum_Ico_consecutive]
      · omega
      · have : (r + 1) * 2 ^ (h + 1) = r * 2 ^ (h + 1) + 2 ^ h + 2 ^ h := by rw [pow_succ]; ring
        omega

/-- At the CSA root `(h = L, r = 1)`, the two `(L + 1)`-bit output streams sum to the exact
cardinality of `f⁻¹(true)` on `[0, 2 ^ L)`. -/
theorem csaNodePair_root_sum (L : ℕ) (f : ℕ → Bool) :
    bitStreamVal (csaNodePair L f L 1).1 (L + 1) +
      bitStreamVal (csaNodePair L f L 1).2 (L + 1) =
    ∑ idx ∈ Finset.range (2 ^ L), boolToNat (f idx) := by
  have h := csaNodePair_sum L f L le_rfl 1 (by simp) (by simp)
  have h1 : 1 * 2 ^ L - 2 ^ L = 0 := by simp
  have h2 : (1 + 1) * 2 ^ L - 2 ^ L = 2 ^ L := by omega
  rw [h1, h2, Nat.Ico_zero_eq_range] at h
  exact h

/-! ### Auxiliary pure `IsFO` formulas for `majCSA` -/

/-- Pure `IsFO` formula on `Fin H → Fin n` (`H ≥ 1`) expressing `lexRank e = 1`. -/
noncomputable def isOneTupleFOM (H : ℕ) (_hH : 1 ≤ H) : FOMFormula emptyLanguage (Fin H) :=
  FOMFormula.iAnd fun i : Fin H =>
    if i.val + 1 = H then FOMFormula.isOne i else FOMFormula.isZero i

theorem isFO_isOneTupleFOM (H : ℕ) (hH : 1 ≤ H) : FOMFormula.IsFO (isOneTupleFOM H hH) :=
  FOMFormula.isFO_iAnd _ fun i => by split_ifs <;> simp

theorem realize_isOneTupleFOM {n H : ℕ} (hn : 2 ≤ n) (hH : 1 ≤ H) (e : Fin H → Fin n) :
    (isOneTupleFOM H hH).Realize e ↔ lexRank e = 1 := by
  simp only [isOneTupleFOM, FOMFormula.realize_iAnd]
  let iLast : Fin H := ⟨H - 1, by omega⟩
  constructor
  · intro hall
    rw [Cslib.Logic.FO.Ordered.lexRank_apply, Finset.sum_eq_single iLast]
    · have h1 := hall iLast
      have heq : iLast.val + 1 = H := by dsimp [iLast]; omega
      simp only [heq, ↓reduceIte, FOMFormula.realize_isOne] at h1
      have hrev : H - (iLast.val + 1) = 0 := by dsimp [iLast]; omega
      simp [h1, hrev]
    · intro i _ hne
      have hne' : i.val + 1 ≠ H := fun heq => hne (Fin.ext (by dsimp [iLast]; omega))
      have hi := hall i
      simp only [hne', ↓reduceIte, FOMFormula.realize_isZero] at hi
      simp [hi]
    · intro hnot; exact absurd (Finset.mem_univ iLast) hnot
  · intro hr
    have hzeros : ∀ i : Fin H, i.val + 1 ≠ H → (e i).val = 0 := by
      intro i hi
      by_contra hpos
      have hge1 : 1 ≤ (e i).val := by omega
      have hexp : 1 ≤ H - (i.val + 1) := by omega
      have hpow : n ≤ n ^ (H - (i.val + 1)) := by
        calc n = n ^ 1 := (pow_one n).symm
          _ ≤ n ^ (H - (i.val + 1)) := Nat.pow_le_pow_right (by omega) hexp
      have hterm : n ≤ (e i).val * n ^ (H - (i.val + 1)) :=
        le_trans hpow (Nat.le_mul_of_pos_left _ hge1)
      have hle : (e i).val * n ^ (H - (i.val + 1)) ≤ lexRank e := by
        rw [Cslib.Logic.FO.Ordered.lexRank_apply]
        exact Finset.single_le_sum (f := fun j : Fin H => (e j).val * n ^ (H - (j.val + 1)))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    intro i
    by_cases hi : i.val + 1 = H
    · simp only [hi, ↓reduceIte, FOMFormula.realize_isOne]
      rw [Cslib.Logic.FO.Ordered.lexRank_apply, Finset.sum_eq_single iLast] at hr
      · have hrev : H - (iLast.val + 1) = 0 := by dsimp [iLast]; omega
        have hieq : i = iLast := Fin.ext (by dsimp [iLast]; omega)
        rw [hieq]; simpa [hrev] using hr
      · intro j _ hne
        have hne' : j.val + 1 ≠ H := fun heq => hne (Fin.ext (by dsimp [iLast]; omega))
        simp [hzeros j hne']
      · intro hnot; exact absurd (Finset.mem_univ iLast) hnot
    · simp only [hi, ↓reduceIte, FOMFormula.realize_isZero]; exact hzeros i hi

/-- Pure `IsFO` formula expressing `lexRank j < k * bitWidth n + 1`. -/
noncomputable def csaLtWFOM (k : ℕ) : FOMFormula emptyLanguage (Fin (2 * k + 2)) :=
  FOMFormula.exs (2 * k + 2) (FOMFormula.and ((isCSAWFOM k).relabel Sum.inr)
    (FOMFormula.tupleLt Sum.inl Sum.inr))

theorem isFO_csaLtWFOM (k : ℕ) : FOMFormula.IsFO (csaLtWFOM k) :=
  FOMFormula.isFO_exs _ _ ⟨FOMFormula.isFO_relabel _ _ (isFO_isCSAWFOM k),
    FOMFormula.isFO_tupleLt _ _⟩

theorem realize_csaLtWFOM {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (j : Fin (2 * k + 2) → Fin n) :
    (csaLtWFOM k).Realize j ↔ lexRank j < k * bitWidth n + 1 := by
  simp only [csaLtWFOM, FOMFormula.realize_exs, FOMFormula.realize_and, FOMFormula.realize_relabel,
    FOMFormula.realize_tupleLt, Sum.elim_inl, Sum.elim_inr]
  have c1 : ∀ w : Fin (2 * k + 2) → Fin n,
      (Sum.elim j w ∘ (Sum.inr : Fin (2 * k + 2) → Fin (2 * k + 2) ⊕ Fin (2 * k + 2))) = w :=
    fun _ => by funext i; rfl
  simp_rw [c1, realize_isCSAWFOM hn hk]
  change (∃ w : Fin (2 * k + 2) → Fin n, lexRank w = k * bitWidth n + 1 ∧
    lexRank j < lexRank w) ↔ _
  constructor
  · rintro ⟨w, hw, hlt⟩; omega
  · intro hlt
    let w : Fin (2 * k + 2) → Fin n := lexEquiv.symm ⟨k * bitWidth n + 1, csaW_lt hn hk⟩
    have hw : lexRank w = k * bitWidth n + 1 := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    exact ⟨w, hw, by omega⟩

/-! ### CSA gate tags, tuple wiring, circuit, and kind/input uniformity -/

namespace UniformBoolNC1MultiFamily

/-- The `24` new gate tags of a 4-to-2 CSA binary heap. -/
inductive CSATag : Type where
  | out (isC : Bool) : CSATag
  | fa (stage2 : Bool) (q : Fin 10) : CSATag
  | zero : CSATag
  | root : CSATag
  deriving DecidableEq

/-- Encoding of `CSATag` into `Fin 24`. -/
@[expose] def csaTagToFin : CSATag → Fin 24
  | .out false => ⟨0, by decide⟩
  | .out true => ⟨1, by decide⟩
  | .fa false q => ⟨2 + q.val, by omega⟩
  | .fa true q => ⟨12 + q.val, by omega⟩
  | .zero => ⟨22, by decide⟩
  | .root => ⟨23, by decide⟩

/-- Decoding of `Fin 24` back into `CSATag`. -/
@[expose] def csaFinToTag (i : Fin 24) : CSATag :=
  if i.val = 0 then .out false
  else if i.val = 1 then .out true
  else if hi1 : i.val < 12 then .fa false ⟨i.val - 2, by omega⟩
  else if hi2 : i.val < 22 then .fa true ⟨i.val - 12, by omega⟩
  else if i.val = 22 then .zero
  else .root

/-- Equivalence between `Fin 24` and `CSATag`. -/
@[expose] def csaTagFinEquiv : Fin 24 ≃ CSATag where
  toFun := csaFinToTag
  invFun := csaTagToFin
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by
    cases x with
    | out b => cases b <;> rfl
    | fa s q => cases s <;> fin_cases q <;> rfl
    | zero => rfl
    | root => rfl

section CSACirc

variable {m k : ℕ} {P : ∀ n, 0 < n → (Fin n → Bool) → (Fin (m + k) → Fin n) → Prop}

/-- Tuple block size `2 * k + 2` for CSA bit/heap indices. -/
abbrev csaH (k : ℕ) : ℕ := 2 * k + 2

theorem csaH_eq (k : ℕ) : csaH k = 2 * k + 2 := by rfl
theorem csaH_ge_two (k : ℕ) : 2 ≤ csaH k := by rw [csaH_eq]; omega

/-- Gate-tuple dimension for `majCSA`. -/
abbrev csaD (F : UniformBoolNC1MultiFamily (m + k) P) : ℕ := max F.dim (m + 2 * csaH k)

/-- Embedding of original circuit tuple coordinates into `Fin (csaD F)`. -/
@[expose] def csaToOld (F : UniformBoolNC1MultiFamily (m + k) P) : Fin F.dim → Fin (csaD F) :=
  fun i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_left _ _)⟩

theorem csaToOld_val (F : UniformBoolNC1MultiFamily (m + k) P) (i : Fin F.dim) :
    (csaToOld F i).val = i.val := by rfl

/-- Embedding of free-parameter coordinates into `Fin (csaD F)`. -/
@[expose] def csaToFree (F : UniformBoolNC1MultiFamily (m + k) P) : Fin m → Fin (csaD F) :=
  fun i => ⟨i.val, lt_of_lt_of_le (by omega) (Nat.le_max_right F.dim (m + 2 * csaH k))⟩

theorem csaToFree_val (F : UniformBoolNC1MultiFamily (m + k) P) (i : Fin m) :
    (csaToFree F i).val = i.val := by rfl

/-- Embedding of bit-position coordinates into `Fin (csaD F)`. -/
@[expose] def csaToBit (F : UniformBoolNC1MultiFamily (m + k) P) : Fin (csaH k) → Fin (csaD F) :=
  fun i => ⟨m + i.val, lt_of_lt_of_le (by omega) (Nat.le_max_right F.dim (m + 2 * csaH k))⟩

theorem csaToBit_val (F : UniformBoolNC1MultiFamily (m + k) P) (i : Fin (csaH k)) :
    (csaToBit F i).val = m + i.val := by rfl

/-- Embedding of CSA heap-node coordinates into `Fin (csaD F)`. -/
@[expose] def csaToHeap (F : UniformBoolNC1MultiFamily (m + k) P) : Fin (csaH k) → Fin (csaD F) :=
  fun i => ⟨m + csaH k + i.val, lt_of_lt_of_le (by omega) (Nat.le_max_right F.dim (m + 2 * csaH k))⟩

theorem csaToHeap_val (F : UniformBoolNC1MultiFamily (m + k) P) (i : Fin (csaH k)) :
    (csaToHeap F i).val = m + csaH k + i.val := by rfl

/-- Coordinate holding the root output selector bit (`0` for sum, `1` for carry). -/
@[expose] def csaSelIdx (F : UniformBoolNC1MultiFamily (m + k) P) : Fin (csaD F) :=
  ⟨m + csaH k, lt_of_lt_of_le (by unfold csaH; omega) (Nat.le_max_right F.dim (m + 2 * csaH k))⟩

theorem csaSelIdx_val (F : UniformBoolNC1MultiFamily (m + k) P) :
    (csaSelIdx F).val = m + csaH k := by rfl

/-- Assemble a padded `csaD F`-tuple from free parameters `v`, bit index `j`, and heap node `h`. -/
@[expose] def csaMkTuple (F : UniformBoolNC1MultiFamily (m + k) P) {n : ℕ} (hn : 0 < n)
    (v : Fin m → Fin n) (j h : Fin (csaH k) → Fin n) : Fin (csaD F) → Fin n :=
  padTuple (d := csaD F) hn (Fin.append (Fin.append v j) h)

theorem csaMkTuple_comp_toFree (F : UniformBoolNC1MultiFamily (m + k) P) {n : ℕ}
    (hn : 0 < n) (v : Fin m → Fin n) (j h : Fin (csaH k) → Fin n) :
    csaMkTuple F hn v j h ∘ csaToFree F = v := by
  funext i
  simp only [Function.comp_apply, csaMkTuple, padTuple_apply, csaToFree,
    show i.val < m + csaH k + csaH k by omega, ↓reduceDIte]
  have h1 : (⟨i.val, by omega⟩ : Fin (m + csaH k + csaH k)) =
      Fin.castAdd (csaH k) ⟨i.val, by omega⟩ := rfl
  have h2 : (⟨i.val, by omega⟩ : Fin (m + csaH k)) = Fin.castAdd (csaH k) i := rfl
  rw [h1, Fin.append_left, h2, Fin.append_left]

theorem csaMkTuple_comp_toBit (F : UniformBoolNC1MultiFamily (m + k) P) {n : ℕ}
    (hn : 0 < n) (v : Fin m → Fin n) (j h : Fin (csaH k) → Fin n) :
    csaMkTuple F hn v j h ∘ csaToBit F = j := by
  funext i
  simp only [Function.comp_apply, csaMkTuple, padTuple_apply, csaToBit,
    show m + i.val < m + csaH k + csaH k by omega, ↓reduceDIte]
  have h1 : (⟨m + i.val, by omega⟩ : Fin (m + csaH k + csaH k)) =
      Fin.castAdd (csaH k) ⟨m + i.val, by omega⟩ := rfl
  have h2 : (⟨m + i.val, by omega⟩ : Fin (m + csaH k)) = Fin.natAdd m i := rfl
  rw [h1, Fin.append_left, h2, Fin.append_right]

theorem csaMkTuple_comp_toHeap (F : UniformBoolNC1MultiFamily (m + k) P) {n : ℕ}
    (hn : 0 < n) (v : Fin m → Fin n) (j h : Fin (csaH k) → Fin n) :
    csaMkTuple F hn v j h ∘ csaToHeap F = h := by
  funext i
  simp only [Function.comp_apply, csaMkTuple, padTuple_apply, csaToHeap,
    show m + csaH k + i.val < m + csaH k + csaH k by omega, ↓reduceDIte]
  have h1 : (⟨m + csaH k + i.val, by omega⟩ : Fin (m + csaH k + csaH k)) =
      Fin.natAdd (m + csaH k) i := rfl
  rw [h1, Fin.append_right]

theorem csaMkTuple_eq_iff (F : UniformBoolNC1MultiFamily (m + k) P) {n : ℕ} (hn : 0 < n)
    (v : Fin m → Fin n) (j h : Fin (csaH k) → Fin n) (u : Fin (csaD F) → Fin n) :
    csaMkTuple F hn v j h = u ↔
      (∀ i : Fin m, v i = u (csaToFree F i)) ∧
      (∀ i : Fin (csaH k), j i = u (csaToBit F i)) ∧
      (∀ i : Fin (csaH k), h i = u (csaToHeap F i)) ∧
      (∀ i : Fin (csaD F), m + 2 * csaH k ≤ i.val → (u i).val = 0) := by
  constructor
  · intro hu
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i hi => by
      rw [← hu]; simp [csaMkTuple, padTuple_apply, show ¬ i.val < m + csaH k + csaH k by omega]⟩
    · rw [← hu]; exact (congrFun (csaMkTuple_comp_toFree F hn v j h) i).symm
    · rw [← hu]; exact (congrFun (csaMkTuple_comp_toBit F hn v j h) i).symm
    · rw [← hu]; exact (congrFun (csaMkTuple_comp_toHeap F hn v j h) i).symm
  · rintro ⟨hv, hj, hh, ht⟩
    funext i
    by_cases hi : i.val < m + csaH k + csaH k
    · simp only [csaMkTuple, padTuple_apply, hi, ↓reduceDIte]
      by_cases hi1 : i.val < m + csaH k
      · have h1 : (⟨i.val, hi⟩ : Fin (m + csaH k + csaH k)) =
            Fin.castAdd (csaH k) ⟨i.val, hi1⟩ := rfl
        rw [h1, Fin.append_left]
        by_cases him : i.val < m
        · have h2 : (⟨i.val, hi1⟩ : Fin (m + csaH k)) = Fin.castAdd (csaH k) ⟨i.val, him⟩ := rfl
          rw [h2, Fin.append_left]; exact hv ⟨i.val, him⟩
        · have h2 : (⟨i.val, hi1⟩ : Fin (m + csaH k)) = Fin.natAdd m ⟨i.val - m, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h2, Fin.append_right]
          have hbi := hj ⟨i.val - m, by omega⟩
          have hi' : csaToBit F ⟨i.val - m, by omega⟩ = i := Fin.ext (by dsimp [csaToBit]; omega)
          rwa [hi'] at hbi
      · have h1 : (⟨i.val, hi⟩ : Fin (m + csaH k + csaH k)) =
            Fin.natAdd (m + csaH k) ⟨i.val - (m + csaH k), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h1, Fin.append_right]
        have hhi := hh ⟨i.val - (m + csaH k), by omega⟩
        have hi' : csaToHeap F ⟨i.val - (m + csaH k), by omega⟩ = i :=
          Fin.ext (by dsimp [csaToHeap]; omega)
        rwa [hi'] at hhi
    · simp only [csaMkTuple, padTuple_apply, hi, ↓reduceDIte]
      exact Fin.ext (ht i (by omega)).symm

/-- Decomposition of the extended CSA gate tags `Fin (F.tags + 24)` into old tags and `CSATag`. -/
@[expose] def csaTagEquiv (F : UniformBoolNC1MultiFamily (m + k) P) :
    Fin (F.tags + 24) ≃ Fin F.tags ⊕ CSATag :=
  finSumFinEquiv.symm.trans ((Equiv.refl _).sumCongr csaTagFinEquiv)

/-- Embed a `CSATag` into the combined gate-tag set `Fin (F.tags + 24)`. -/
@[expose] def csaTag (F : UniformBoolNC1MultiFamily (m + k) P) (c : CSATag) : Fin (F.tags + 24) :=
  (csaTagEquiv F).symm (.inr c)

theorem csaTagEquiv_csaTag (F : UniformBoolNC1MultiFamily (m + k) P) (c : CSATag) :
    csaTagEquiv F (csaTag F c) = .inr c := by
  simp only [csaTag, Equiv.apply_symm_apply]

theorem csaTag_eq_iff_equiv (F : UniformBoolNC1MultiFamily (m + k) P)
    (t : Fin (F.tags + 24)) (c : CSATag) :
    t = csaTag F c ↔ csaTagEquiv F t = .inr c := by
  constructor
  · rintro rfl; exact csaTagEquiv_csaTag F c
  · intro h; exact (csaTagEquiv F).injective (h.trans (csaTagEquiv_csaTag F c).symm)

private noncomputable def csaLevelGe2 (F : UniformBoolNC1MultiFamily (m + k) P)
    (n : ℕ) (hn : 0 < n) (g : Fin (F.tags + 24) × (Fin (csaD F) → Fin n)) :
    Fin ((F.circuit n hn).depth + 13 * (k * bitWidth n) + 2 + 1) :=
  let d0 := (F.circuit n hn).depth
  let L := k * bitWidth n
  let W := L + 1
  match csaTagEquiv F g.1 with
  | .inl s =>
      ⟨((F.circuit n hn).level (s, g.2 ∘ csaToOld F)).val, by
        have := ((F.circuit n hn).level (s, g.2 ∘ csaToOld F)).isLt; omega⟩
  | .inr (.out _) =>
      let r := lexRank (g.2 ∘ csaToHeap F)
      let j := lexRank (g.2 ∘ csaToBit F)
      if 1 ≤ r ∧ r < 2 ^ (L + 1) ∧ j < W then
        ⟨d0 + 1 + 13 * (L - Nat.log 2 r), by omega⟩
      else ⟨0, by omega⟩
  | .inr (.fa stage2 q) =>
      let r := lexRank (g.2 ∘ csaToHeap F)
      let j := lexRank (g.2 ∘ csaToBit F)
      if hr : 1 ≤ r ∧ r < 2 ^ L ∧ j < W then
        have hlog : Nat.log 2 r < L :=
          (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hr.2.1
        have hq := faRelLevel_le q
        ⟨d0 + 1 + 13 * (L - Nat.log 2 r - 1) + (if stage2 then 6 else 0) + faRelLevel q, by
          split_ifs <;> omega⟩
      else ⟨0, by omega⟩
  | .inr .zero => ⟨0, by omega⟩
  | .inr .root => Fin.last (d0 + 13 * L + 2)

private noncomputable def csaKindGe2 (F : UniformBoolNC1MultiFamily (m + k) P)
    (n : ℕ) (hn : 0 < n) (g : Fin (F.tags + 24) × (Fin (csaD F) → Fin n)) : BoolNC1GateKind :=
  let L := k * bitWidth n
  let W := L + 1
  match csaTagEquiv F g.1 with
  | .inl s => (F.circuit n hn).kind (s, g.2 ∘ csaToOld F)
  | .inr (.out isC) =>
      let r := lexRank (g.2 ∘ csaToHeap F)
      let j := lexRank (g.2 ∘ csaToBit F)
      if j < W then
        if 1 ≤ r ∧ r < 2 ^ L then
          if isC then (if j = 0 then .const false else .and) else .and
        else if 2 ^ L ≤ r ∧ r < 2 ^ (L + 1) then
          if !isC ∧ j = 0 ∧ validLeaf n k (r - 2 ^ L) then .and else .const false
        else .const false
      else .const false
  | .inr (.fa _ q) =>
      let r := lexRank (g.2 ∘ csaToHeap F)
      let j := lexRank (g.2 ∘ csaToBit F)
      if 1 ≤ r ∧ r < 2 ^ L ∧ j < W then faKind q else .const false
  | .inr .zero => .const false
  | .inr .root =>
      let j := lexRank (g.2 ∘ csaToBit F)
      let sel := (g.2 (csaSelIdx F)).val
      if j < W ∧ sel < 2 then .and else .const false

private noncomputable def csaChildFaS0 (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    (n : ℕ) (hn : 0 < n) (hn2 : 2 ≤ n) (u : Fin (csaD F) → Fin n)
    (hr : 1 ≤ lexRank (u ∘ csaToHeap F) ∧ lexRank (u ∘ csaToHeap F) < 2 ^ (k * bitWidth n) ∧
      lexRank (u ∘ csaToBit F) < k * bitWidth n + 1) (fc : FAInput) :
    Fin (F.tags + 24) × (Fin (csaD F) → Fin n) :=
  let r := lexRank (u ∘ csaToHeap F)
  have hcube : 2 ^ (k * bitWidth n + 1) < n ^ csaH k := two_pow_csaL_succ_lt hn2 hk
  have h2r : 2 * r < n ^ csaH k := by rw [pow_succ] at hcube; omega
  have h2r1 : 2 * r + 1 < n ^ csaH k := by rw [pow_succ] at hcube; omega
  match fc with
  | .inA =>
      (csaTag F (.out false), csaMkTuple F hn (u ∘ csaToFree F)
        (u ∘ csaToBit F) (lexEquiv.symm ⟨2 * r, h2r⟩))
  | .inB =>
      (csaTag F (.out true), csaMkTuple F hn (u ∘ csaToFree F)
        (u ∘ csaToBit F) (lexEquiv.symm ⟨2 * r, h2r⟩))
  | .inC =>
      (csaTag F (.out false), csaMkTuple F hn (u ∘ csaToFree F)
        (u ∘ csaToBit F) (lexEquiv.symm ⟨2 * r + 1, h2r1⟩))
  | .internal q' =>
      (csaTag F (.fa false q'), csaMkTuple F hn (u ∘ csaToFree F)
        (u ∘ csaToBit F) (u ∘ csaToHeap F))

private noncomputable def csaChildFaS1 (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    (n : ℕ) (hn : 0 < n) (hn2 : 2 ≤ n) (u : Fin (csaD F) → Fin n)
    (hr : 1 ≤ lexRank (u ∘ csaToHeap F) ∧ lexRank (u ∘ csaToHeap F) < 2 ^ (k * bitWidth n) ∧
      lexRank (u ∘ csaToBit F) < k * bitWidth n + 1) (fc : FAInput) :
    Fin (F.tags + 24) × (Fin (csaD F) → Fin n) :=
  let r := lexRank (u ∘ csaToHeap F)
  let j := lexRank (u ∘ csaToBit F)
  have hcube : 2 ^ (k * bitWidth n + 1) < n ^ csaH k := two_pow_csaL_succ_lt hn2 hk
  have hWlt : k * bitWidth n + 1 < n ^ csaH k := csaW_lt hn2 hk
  have h2r1 : 2 * r + 1 < n ^ csaH k := by rw [pow_succ] at hcube; omega
  match fc with
  | .inA =>
      (csaTag F (.fa false 9), csaMkTuple F hn (u ∘ csaToFree F)
        (u ∘ csaToBit F) (u ∘ csaToHeap F))
  | .inB =>
      (csaTag F (.out true), csaMkTuple F hn (u ∘ csaToFree F)
        (u ∘ csaToBit F) (lexEquiv.symm ⟨2 * r + 1, h2r1⟩))
  | .inC =>
      if j = 0 then
        (csaTag F .zero, csaMkTuple F hn (u ∘ csaToFree F)
          (u ∘ csaToBit F) (u ∘ csaToHeap F))
      else
        (csaTag F (.fa false 5), csaMkTuple F hn (u ∘ csaToFree F)
          (lexEquiv.symm ⟨j - 1, by omega⟩) (u ∘ csaToHeap F))
  | .internal q' =>
      (csaTag F (.fa true q'), csaMkTuple F hn (u ∘ csaToFree F)
        (u ∘ csaToBit F) (u ∘ csaToHeap F))

private noncomputable def csaChildGe2 (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    (n : ℕ) (hn : 0 < n) (hn2 : 2 ≤ n)
    (g : Fin (F.tags + 24) × (Fin (csaD F) → Fin n)) (p : Fin 2) :
    Fin (F.tags + 24) × (Fin (csaD F) → Fin n) :=
  let L := k * bitWidth n
  let W := L + 1
  have hcube : 2 ^ (L + 1) < n ^ csaH k := two_pow_csaL_succ_lt hn2 hk
  have hWlt : W < n ^ csaH k := csaW_lt hn2 hk
  have h1lt : 1 < n ^ csaH k := by
    have : 1 < 2 ^ (L + 1) := by have := Nat.one_le_pow L 2 (by decide); rw [pow_succ]; omega
    omega
  match csaTagEquiv F g.1 with
  | .inl s =>
      let ch := (F.circuit n hn).child (s, g.2 ∘ csaToOld F) p
      ((csaTagEquiv F).symm (.inl ch.1), padTuple (d := csaD F) hn ch.2)
  | .inr (.out isC) =>
      let r := lexRank (g.2 ∘ csaToHeap F)
      let j := lexRank (g.2 ∘ csaToBit F)
      if hj : j < W then
        if hr : 1 ≤ r ∧ r < 2 ^ L then
          if isC then
            if hj0 : j = 0 then g
            else (csaTag F (.fa true 5), csaMkTuple F hn (g.2 ∘ csaToFree F)
              (lexEquiv.symm ⟨j - 1, by omega⟩) (g.2 ∘ csaToHeap F))
          else
            (csaTag F (.fa true 9), csaMkTuple F hn (g.2 ∘ csaToFree F)
              (g.2 ∘ csaToBit F) (g.2 ∘ csaToHeap F))
        else if hl : 2 ^ L ≤ r ∧ r < 2 ^ (L + 1) then
          if hv : !isC ∧ j = 0 ∧ validLeaf n k (r - 2 ^ L) then
            ((csaTagEquiv F).symm (.inl F.outTag),
              padTuple (d := csaD F) hn
                (Fin.append (g.2 ∘ csaToFree F) (decodeLeaf n k (r - 2 ^ L) hv.2.2)))
          else g
        else g
      else g
  | .inr (.fa stage2 q) =>
      let r := lexRank (g.2 ∘ csaToHeap F)
      let j := lexRank (g.2 ∘ csaToBit F)
      if hr : 1 ≤ r ∧ r < 2 ^ L ∧ j < W then
        if stage2 then csaChildFaS1 hk F n hn hn2 g.2 hr (faChild q p)
        else csaChildFaS0 hk F n hn hn2 g.2 hr (faChild q p)
      else g
  | .inr .zero => g
  | .inr .root =>
      let j := lexRank (g.2 ∘ csaToBit F)
      let sel := (g.2 (csaSelIdx F)).val
      if j < W ∧ sel < 2 then
        (csaTag F (.out (sel = 1)), csaMkTuple F hn (g.2 ∘ csaToFree F)
          (g.2 ∘ csaToBit F) (lexEquiv.symm ⟨1, h1lt⟩))
      else g

private theorem csa_level_lt_fa_s0 (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    (n : ℕ) (hn : 0 < n) (hn2 : 2 ≤ n) (u : Fin (csaD F) → Fin n) (q : Fin 10)
    (hr : 1 ≤ lexRank (u ∘ csaToHeap F) ∧ lexRank (u ∘ csaToHeap F) < 2 ^ (k * bitWidth n) ∧
      lexRank (u ∘ csaToBit F) < k * bitWidth n + 1)
    (fc : FAInput) (hfc : ∀ q', fc = .internal q' → faRelLevel q' < faRelLevel q) :
    csaLevelGe2 F n hn (csaChildFaS0 hk F n hn hn2 u hr fc) <
    csaLevelGe2 F n hn (csaTag F (.fa false q), u) := by
  have hcube : 2 ^ (k * bitWidth n + 1) < n ^ csaH k := two_pow_csaL_succ_lt hn2 hk
  have hlog : Nat.log 2 (lexRank (u ∘ csaToHeap F)) < k * bitWidth n :=
    (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hr.2.1
  have hlog2r : Nat.log 2 (2 * lexRank (u ∘ csaToHeap F)) =
      Nat.log 2 (lexRank (u ∘ csaToHeap F)) + 1 := by
    rw [mul_comm, Nat.log_mul_base (by decide) (by omega)]
  have hlog2r1 : Nat.log 2 (2 * lexRank (u ∘ csaToHeap F) + 1) =
      Nat.log 2 (lexRank (u ∘ csaToHeap F)) + 1 := by
    have h1 : 2 ^ (Nat.log 2 (lexRank (u ∘ csaToHeap F)) + 1) ≤
        2 * lexRank (u ∘ csaToHeap F) + 1 := by
      rw [pow_succ]; have := Nat.pow_log_le_self 2 (by omega : lexRank (u ∘ csaToHeap F) ≠ 0)
      omega
    have h2 : 2 * lexRank (u ∘ csaToHeap F) + 1 <
        2 ^ (Nat.log 2 (lexRank (u ∘ csaToHeap F)) + 1 + 1) := by
      rw [pow_succ, pow_succ]
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (lexRank (u ∘ csaToHeap F))
      rw [pow_succ] at this; omega
    exact (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr ⟨h1, h2⟩
  have hqpos := faRelLevel_pos q
  have h2r_val : lexRank (lexEquiv.symm ⟨2 * lexRank (u ∘ csaToHeap F), by
      rw [pow_succ] at hcube; omega⟩ : Fin (csaH k) → Fin n) = 2 * lexRank (u ∘ csaToHeap F) := by
    change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
  have h2r1_val : lexRank (lexEquiv.symm ⟨2 * lexRank (u ∘ csaToHeap F) + 1, by
      rw [pow_succ] at hcube; omega⟩ : Fin (csaH k) → Fin n) =
      2 * lexRank (u ∘ csaToHeap F) + 1 := by
    change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
  have hcond2r : 1 ≤ 2 * lexRank (u ∘ csaToHeap F) ∧
      2 * lexRank (u ∘ csaToHeap F) < 2 ^ (k * bitWidth n + 1) ∧
      lexRank (u ∘ csaToBit F) < k * bitWidth n + 1 := by rw [pow_succ]; omega
  have hcond2r1 : 1 ≤ 2 * lexRank (u ∘ csaToHeap F) + 1 ∧
      2 * lexRank (u ∘ csaToHeap F) + 1 < 2 ^ (k * bitWidth n + 1) ∧
      lexRank (u ∘ csaToBit F) < k * bitWidth n + 1 := by rw [pow_succ]; omega
  unfold csaLevelGe2 csaChildFaS0
  cases fc with
  | inA | inB =>
      simp only [csaTag, Equiv.apply_symm_apply, csaMkTuple_comp_toBit, csaMkTuple_comp_toHeap,
        h2r_val, hcond2r, hr, and_self, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
      rw [Fin.lt_def]; dsimp only; rw [hlog2r]; omega
  | inC =>
      simp only [csaTag, Equiv.apply_symm_apply, csaMkTuple_comp_toBit, csaMkTuple_comp_toHeap,
        h2r1_val, hcond2r1, hr, and_self, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
      rw [Fin.lt_def]; dsimp only; rw [hlog2r1]; omega
  | internal q' =>
      have hlt := hfc q' rfl
      simp only [csaTag, Equiv.apply_symm_apply, csaMkTuple_comp_toBit, csaMkTuple_comp_toHeap,
        hr, and_self, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
      rw [Fin.lt_def]; dsimp only; omega

private theorem csa_level_lt_fa_s1 (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    (n : ℕ) (hn : 0 < n) (hn2 : 2 ≤ n) (u : Fin (csaD F) → Fin n) (q : Fin 10)
    (hr : 1 ≤ lexRank (u ∘ csaToHeap F) ∧ lexRank (u ∘ csaToHeap F) < 2 ^ (k * bitWidth n) ∧
      lexRank (u ∘ csaToBit F) < k * bitWidth n + 1)
    (fc : FAInput) (hfc : ∀ q', fc = .internal q' → faRelLevel q' < faRelLevel q) :
    csaLevelGe2 F n hn (csaChildFaS1 hk F n hn hn2 u hr fc) <
    csaLevelGe2 F n hn (csaTag F (.fa true q), u) := by
  have hcube : 2 ^ (k * bitWidth n + 1) < n ^ csaH k := two_pow_csaL_succ_lt hn2 hk
  have hWlt : k * bitWidth n + 1 < n ^ csaH k := csaW_lt hn2 hk
  have hlog : Nat.log 2 (lexRank (u ∘ csaToHeap F)) < k * bitWidth n :=
    (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hr.2.1
  have hlog2r1 : Nat.log 2 (2 * lexRank (u ∘ csaToHeap F) + 1) =
      Nat.log 2 (lexRank (u ∘ csaToHeap F)) + 1 := by
    have h1 : 2 ^ (Nat.log 2 (lexRank (u ∘ csaToHeap F)) + 1) ≤
        2 * lexRank (u ∘ csaToHeap F) + 1 := by
      rw [pow_succ]; have := Nat.pow_log_le_self 2 (by omega : lexRank (u ∘ csaToHeap F) ≠ 0)
      omega
    have h2 : 2 * lexRank (u ∘ csaToHeap F) + 1 <
        2 ^ (Nat.log 2 (lexRank (u ∘ csaToHeap F)) + 1 + 1) := by
      rw [pow_succ, pow_succ]
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (lexRank (u ∘ csaToHeap F))
      rw [pow_succ] at this; omega
    exact (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr ⟨h1, h2⟩
  have hqpos := faRelLevel_pos q
  have h2r1_val : lexRank (lexEquiv.symm ⟨2 * lexRank (u ∘ csaToHeap F) + 1, by
      rw [pow_succ] at hcube; omega⟩ : Fin (csaH k) → Fin n) =
      2 * lexRank (u ∘ csaToHeap F) + 1 := by
    change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
  have hcond2r1 : 1 ≤ 2 * lexRank (u ∘ csaToHeap F) + 1 ∧
      2 * lexRank (u ∘ csaToHeap F) + 1 < 2 ^ (k * bitWidth n + 1) ∧
      lexRank (u ∘ csaToBit F) < k * bitWidth n + 1 := by rw [pow_succ]; omega
  unfold csaLevelGe2 csaChildFaS1
  cases fc with
  | inA =>
      simp only [csaTag, Equiv.apply_symm_apply, csaMkTuple_comp_toBit, csaMkTuple_comp_toHeap,
        hr, and_self, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
      rw [Fin.lt_def]; dsimp only
      have h9 : faRelLevel 9 = 6 := rfl; omega
  | inB =>
      simp only [csaTag, Equiv.apply_symm_apply, csaMkTuple_comp_toBit, csaMkTuple_comp_toHeap,
        h2r1_val, hcond2r1, hr, and_self, ↓reduceDIte, ↓reduceIte]
      rw [Fin.lt_def]; dsimp only; rw [hlog2r1]; omega
  | inC =>
      simp only [csaTag, Equiv.apply_symm_apply, hr, and_self, ↓reduceDIte, ↓reduceIte]
      by_cases hj0 : lexRank (u ∘ csaToBit F) = 0
      · simp only [hj0, ↓reduceIte, Equiv.apply_symm_apply]
        rw [Fin.lt_def]; dsimp only; omega
      · have hpred_j : lexRank (lexEquiv.symm ⟨lexRank (u ∘ csaToBit F) - 1, by omega⟩ :
            Fin (csaH k) → Fin n) = lexRank (u ∘ csaToBit F) - 1 := by
          change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
        have hcond : 1 ≤ lexRank (u ∘ csaToHeap F) ∧
            lexRank (u ∘ csaToHeap F) < 2 ^ (k * bitWidth n) ∧
            lexRank (u ∘ csaToBit F) - 1 < k * bitWidth n + 1 := ⟨hr.1, hr.2.1, by omega⟩
        simp only [hj0, ↓reduceIte, Equiv.apply_symm_apply, csaMkTuple_comp_toBit,
          csaMkTuple_comp_toHeap, hpred_j, hcond, and_self, Bool.false_eq_true, ↓reduceDIte]
        rw [Fin.lt_def]; dsimp only
        have h5 : faRelLevel 5 = 3 := rfl; omega
  | internal q' =>
      have hlt := hfc q' rfl
      simp only [csaTag, Equiv.apply_symm_apply, csaMkTuple_comp_toBit, csaMkTuple_comp_toHeap,
        hr, and_self, ↓reduceDIte, ↓reduceIte]
      rw [Fin.lt_def]; dsimp only; omega

private theorem csa_level_lt_ge2 (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    (n : ℕ) (hn : 0 < n) (hn2 : 2 ≤ n)
    (g : Fin (F.tags + 24) × (Fin (csaD F) → Fin n)) (p : Fin 2)
    (hg : csaKindGe2 F n hn g = .not ∨ csaKindGe2 F n hn g = .and ∨ csaKindGe2 F n hn g = .or)
    (hright : p = 1 → csaKindGe2 F n hn g = .and ∨ csaKindGe2 F n hn g = .or) :
    csaLevelGe2 F n hn (csaChildGe2 hk F n hn hn2 g p) < csaLevelGe2 F n hn g := by
  have hcube : 2 ^ (k * bitWidth n + 1) < n ^ csaH k := two_pow_csaL_succ_lt hn2 hk
  have hWlt : k * bitWidth n + 1 < n ^ csaH k := csaW_lt hn2 hk
  unfold csaKindGe2 at hg hright
  unfold csaLevelGe2 csaChildGe2
  cases ht : csaTagEquiv F g.1 with
  | inl s =>
      simp only [ht] at hg hright ⊢
      have hpad : padTuple (d := csaD F) hn
          ((F.circuit n hn).child (s, g.2 ∘ csaToOld F) p).2 ∘ csaToOld F =
          ((F.circuit n hn).child (s, g.2 ∘ csaToOld F) p).2 :=
        funext fun i => by simp [padTuple_apply, csaToOld, i.isLt]
      simp only [Equiv.apply_symm_apply, hpad]
      rw [Fin.lt_def]
      fin_cases p
      · exact (F.circuit n hn).level_lt_left (s, g.2 ∘ csaToOld F) hg
      · exact (F.circuit n hn).level_lt_right (s, g.2 ∘ csaToOld F) (hright rfl)
  | inr c => cases c with
    | out isC =>
        simp only [ht] at hg ⊢
        by_cases hj : lexRank (g.2 ∘ csaToBit F) < k * bitWidth n + 1
        · by_cases hr : 1 ≤ lexRank (g.2 ∘ csaToHeap F) ∧
              lexRank (g.2 ∘ csaToHeap F) < 2 ^ (k * bitWidth n)
          · have hlog : Nat.log 2 (lexRank (g.2 ∘ csaToHeap F)) < k * bitWidth n :=
              (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hr.2
            have hr2 : 1 ≤ lexRank (g.2 ∘ csaToHeap F) ∧
                lexRank (g.2 ∘ csaToHeap F) < 2 ^ (k * bitWidth n + 1) ∧
                lexRank (g.2 ∘ csaToBit F) < k * bitWidth n + 1 :=
              ⟨hr.1, by rw [pow_succ]; omega, hj⟩
            cases isC with
            | false =>
                simp only [hj, hr, hr2, and_self, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
                simp only [csaTag, Equiv.apply_symm_apply, csaMkTuple_comp_toBit,
                  csaMkTuple_comp_toHeap]
                have hcond : 1 ≤ lexRank (g.2 ∘ csaToHeap F) ∧
                    lexRank (g.2 ∘ csaToHeap F) < 2 ^ (k * bitWidth n) ∧
                    lexRank (g.2 ∘ csaToBit F) < k * bitWidth n + 1 := ⟨hr.1, hr.2, hj⟩
                simp only [hcond, and_self, ↓reduceDIte, ↓reduceIte]
                rw [Fin.lt_def]; dsimp only
                have h9 : faRelLevel 9 = 6 := rfl; omega
            | true =>
                by_cases hj0 : lexRank (g.2 ∘ csaToBit F) = 0
                · simp only [hj, hr, and_self, ↓reduceIte] at hg
                  simp only [hj0, ↓reduceIte] at hg
                  rcases hg with h | h | h <;> cases h
                · have hpred_j : lexRank (lexEquiv.symm
                      ⟨lexRank (g.2 ∘ csaToBit F) - 1, by omega⟩ : Fin (csaH k) → Fin n) =
                      lexRank (g.2 ∘ csaToBit F) - 1 := by
                    change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
                  simp only [hj, hr, hr2, and_self, hj0, ↓reduceDIte, ↓reduceIte]
                  simp only [csaTag, Equiv.apply_symm_apply, csaMkTuple_comp_toBit,
                    csaMkTuple_comp_toHeap, hpred_j]
                  have hcond : 1 ≤ lexRank (g.2 ∘ csaToHeap F) ∧
                      lexRank (g.2 ∘ csaToHeap F) < 2 ^ (k * bitWidth n) ∧
                      lexRank (g.2 ∘ csaToBit F) - 1 < k * bitWidth n + 1 :=
                    ⟨hr.1, hr.2, by omega⟩
                  simp only [hcond, and_self, ↓reduceDIte, ↓reduceIte]
                  rw [Fin.lt_def]; dsimp only
                  have h5 : faRelLevel 5 = 3 := rfl; omega
          · by_cases hl : 2 ^ (k * bitWidth n) ≤ lexRank (g.2 ∘ csaToHeap F) ∧
                lexRank (g.2 ∘ csaToHeap F) < 2 ^ (k * bitWidth n + 1)
            · by_cases hv : !isC ∧ lexRank (g.2 ∘ csaToBit F) = 0 ∧
                  validLeaf n k (lexRank (g.2 ∘ csaToHeap F) - 2 ^ (k * bitWidth n))
              · have hr2 : 1 ≤ lexRank (g.2 ∘ csaToHeap F) ∧
                    lexRank (g.2 ∘ csaToHeap F) < 2 ^ (k * bitWidth n + 1) ∧
                    lexRank (g.2 ∘ csaToBit F) < k * bitWidth n + 1 := by
                  have := Nat.one_le_pow (k * bitWidth n) 2 (by decide); exact ⟨by omega, hl.2, hj⟩
                simp only [hj, hr, hl, and_self, ↓reduceDIte]
                simp only [hv, and_self, ↓reduceDIte, Equiv.apply_symm_apply, hr2, ↓reduceIte]
                rw [Fin.lt_def]; dsimp only
                exact Nat.lt_of_lt_of_le (Fin.isLt _) (by omega)
              · simp only [hj, hr, hl, hv, and_self, ↓reduceIte] at hg
                rcases hg with h | h | h <;> cases h
            · simp only [hj, hr, hl, ↓reduceIte] at hg
              rcases hg with h | h | h <;> cases h
        · simp only [hj, ↓reduceIte] at hg; rcases hg with h | h | h <;> cases h
    | fa stage2 q =>
        by_cases hr : 1 ≤ lexRank (g.2 ∘ csaToHeap F) ∧
            lexRank (g.2 ∘ csaToHeap F) < 2 ^ (k * bitWidth n) ∧
            lexRank (g.2 ∘ csaToBit F) < k * bitWidth n + 1
        · cases stage2 with
          | false =>
              have hres := csa_level_lt_fa_s0 hk F n hn hn2 g.2 q hr (faChild q p)
                (fun q' h => faChild_internal_lt q q' p h)
              simpa only [csaLevelGe2, csaTag, Equiv.apply_symm_apply, hr, and_self,
                Bool.false_eq_true, ↓reduceDIte, ↓reduceIte] using hres
          | true =>
              have hres := csa_level_lt_fa_s1 hk F n hn hn2 g.2 q hr (faChild q p)
                (fun q' h => faChild_internal_lt q q' p h)
              simpa only [csaLevelGe2, csaTag, Equiv.apply_symm_apply, hr, and_self,
                ↓reduceDIte, ↓reduceIte] using hres
        · simp only [ht, hr, ↓reduceIte] at hg; rcases hg with h | h | h <;> cases h
    | zero => simp only [ht] at hg; rcases hg with h | h | h <;> cases h
    | root =>
        simp only [ht] at hg ⊢
        by_cases hact : lexRank (g.2 ∘ csaToBit F) < k * bitWidth n + 1 ∧
            (g.2 (csaSelIdx F)).val < 2
        · have h1lt2 : 1 < 2 ^ (k * bitWidth n + 1) := by
            have := Nat.one_le_pow (k * bitWidth n) 2 (by decide); rw [pow_succ]; omega
          have h1val : lexRank (lexEquiv.symm ⟨1, by omega⟩ : Fin (csaH k) → Fin n) = 1 := by
            change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
          simp only [hact, and_self, ↓reduceIte, csaTag, Equiv.apply_symm_apply,
            csaMkTuple_comp_toBit, csaMkTuple_comp_toHeap, h1val, Nat.log_one_right, Nat.sub_zero]
          rw [Fin.lt_def]
          simp only [Fin.val_last]
          split_ifs <;> (dsimp only; omega)
        · simp only [hact, ↓reduceIte] at hg; rcases hg with h | h | h <;> cases h

/-- The 4-to-2 CSA heap `BoolNC1Circuit` for input length `n`. -/
noncomputable def csaCirc (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    (n : ℕ) (hn : 0 < n) :
    BoolNC1Circuit (Fin (F.tags + 24) × (Fin (csaD F) → Fin n)) n :=
  if hn2 : 2 ≤ n then
    { depth := (F.circuit n hn).depth + 13 * (k * bitWidth n) + 2
      level := csaLevelGe2 F n hn
      kind := csaKindGe2 F n hn
      inputPos := fun g => match csaTagEquiv F g.1 with
        | .inl s => (F.circuit n hn).inputPos (s, g.2 ∘ csaToOld F)
        | .inr _ => ⟨0, hn⟩
      child := csaChildGe2 hk F n hn hn2
      level_lt_left := fun g hg => csa_level_lt_ge2 hk F n hn hn2 g 0 hg (fun h => by cases h)
      level_lt_right := fun g hg =>
        csa_level_lt_ge2 hk F n hn hn2 g 1 (Or.inr hg) (fun _ => hg) }
  else
    { depth := (F.circuit n hn).depth
      level := fun g => match csaTagEquiv F g.1 with
        | .inl s =>
            ⟨((F.circuit n hn).level (s, g.2 ∘ csaToOld F)).val, by
              have := ((F.circuit n hn).level (s, g.2 ∘ csaToOld F)).isLt; omega⟩
        | .inr _ => ⟨0, by omega⟩
      kind := fun g => match csaTagEquiv F g.1 with
        | .inl s => (F.circuit n hn).kind (s, g.2 ∘ csaToOld F)
        | .inr _ => .const false
      inputPos := fun g => match csaTagEquiv F g.1 with
        | .inl s => (F.circuit n hn).inputPos (s, g.2 ∘ csaToOld F)
        | .inr _ => ⟨0, hn⟩
      child := fun g p => match csaTagEquiv F g.1 with
        | .inl s =>
            let ch := (F.circuit n hn).child (s, g.2 ∘ csaToOld F) p
            ((csaTagEquiv F).symm (.inl ch.1), padTuple (d := csaD F) hn ch.2)
        | .inr _ => g
      level_lt_left := fun g hg => by
        cases ht : csaTagEquiv F g.1 with
        | inl s =>
            simp only [ht] at hg ⊢
            rw [Fin.lt_def]; dsimp only
            have hlt := (F.circuit n hn).level_lt_left (s, g.2 ∘ csaToOld F) hg
            have hpad : padTuple (d := csaD F) hn
                ((F.circuit n hn).child (s, g.2 ∘ csaToOld F) 0).2 ∘ csaToOld F =
                ((F.circuit n hn).child (s, g.2 ∘ csaToOld F) 0).2 :=
              funext fun i => by simp [padTuple_apply, csaToOld, i.isLt]
            simp only [Equiv.apply_symm_apply, hpad]; exact hlt
        | inr _ => simp only [ht] at hg; rcases hg with h | h | h <;> cases h
      level_lt_right := fun g hg => by
        cases ht : csaTagEquiv F g.1 with
        | inl s =>
            simp only [ht] at hg ⊢
            rw [Fin.lt_def]; dsimp only
            have hlt := (F.circuit n hn).level_lt_right (s, g.2 ∘ csaToOld F) hg
            have hpad : padTuple (d := csaD F) hn
                ((F.circuit n hn).child (s, g.2 ∘ csaToOld F) 1).2 ∘ csaToOld F =
                ((F.circuit n hn).child (s, g.2 ∘ csaToOld F) 1).2 :=
              funext fun i => by simp [padTuple_apply, csaToOld, i.isLt]
            simp only [Equiv.apply_symm_apply, hpad]; exact hlt
        | inr _ => simp only [ht] at hg; rcases hg with h | h <;> cases h }

/-! #### Gate-kind and input-position FO uniformity -/

/-- Pure FO formula recognizing active CSA output gates for carry (`isC = true`) or sum. -/
noncomputable def csaOutActFOM (F : UniformBoolNC1MultiFamily (m + k) P) (isC : Bool) :
    FOMFormula emptyLanguage (Fin (csaD F)) :=
  let hGe2 := isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (csaD F))
  let hLtW := (csaLtWFOM k).relabel (csaToBit F)
  let hInt := (csaInternalFOM k).relabel (csaToHeap F)
  let hZ := (tupleIsZeroFOM (csaH k)).relabel (csaToBit F)
  let hVal := (csaValidLeafFOM k).relabel (csaToHeap F)
  if isC then FOMFormula.and hGe2 (FOMFormula.and hLtW (FOMFormula.and hInt (FOMFormula.not hZ)))
  else FOMFormula.and hGe2 (FOMFormula.and hLtW (FOMFormula.or hInt (FOMFormula.and hZ hVal)))

theorem isFO_csaOutActFOM (F : UniformBoolNC1MultiFamily (m + k) P) (isC : Bool) :
    FOMFormula.IsFO (csaOutActFOM F isC) := by
  unfold csaOutActFOM
  have hG : FOMFormula.IsFO (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (csaD F))) :=
    FOMFormula.isFO_relabel _ _ isFO_isGeTwoFOM
  have hL : FOMFormula.IsFO ((csaLtWFOM k).relabel (csaToBit F)) :=
    FOMFormula.isFO_relabel _ _ (isFO_csaLtWFOM k)
  have hI : FOMFormula.IsFO ((csaInternalFOM k).relabel (csaToHeap F)) :=
    FOMFormula.isFO_relabel _ _ (isFO_csaInternalFOM k)
  have hZ : FOMFormula.IsFO ((tupleIsZeroFOM (csaH k)).relabel (csaToBit F)) :=
    FOMFormula.isFO_relabel _ _ (isFO_tupleIsZeroFOM _)
  have hV : FOMFormula.IsFO ((csaValidLeafFOM k).relabel (csaToHeap F)) :=
    FOMFormula.isFO_relabel _ _ (isFO_csaValidLeafFOM k)
  cases isC <;> [exact ⟨hG, ⟨hL, ⟨hI, ⟨hZ, hV⟩⟩⟩⟩; exact ⟨hG, ⟨hL, ⟨hI, hZ⟩⟩⟩]

/-- Pure FO formula recognizing active full-adder internal CSA gates. -/
noncomputable def csaFaActFOM (F : UniformBoolNC1MultiFamily (m + k) P) :
    FOMFormula emptyLanguage (Fin (csaD F)) :=
  FOMFormula.and (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (csaD F)))
    (FOMFormula.and ((csaInternalFOM k).relabel (csaToHeap F))
      ((csaLtWFOM k).relabel (csaToBit F)))

theorem isFO_csaFaActFOM (F : UniformBoolNC1MultiFamily (m + k) P) :
    FOMFormula.IsFO (csaFaActFOM F) :=
  ⟨FOMFormula.isFO_relabel _ _ isFO_isGeTwoFOM,
    ⟨FOMFormula.isFO_relabel _ _ (isFO_csaInternalFOM k),
      FOMFormula.isFO_relabel _ _ (isFO_csaLtWFOM k)⟩⟩

/-- Pure FO formula recognizing active root-output CSA gates. -/
noncomputable def csaRootActFOM (F : UniformBoolNC1MultiFamily (m + k) P) :
    FOMFormula emptyLanguage (Fin (csaD F)) :=
  FOMFormula.and (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (csaD F)))
    (FOMFormula.and ((csaLtWFOM k).relabel (csaToBit F))
      (FOMFormula.or (FOMFormula.isZero (csaSelIdx F)) (FOMFormula.isOne (csaSelIdx F))))

theorem isFO_csaRootActFOM (F : UniformBoolNC1MultiFamily (m + k) P) :
    FOMFormula.IsFO (csaRootActFOM F) :=
  ⟨FOMFormula.isFO_relabel _ _ isFO_isGeTwoFOM,
    ⟨FOMFormula.isFO_relabel _ _ (isFO_csaLtWFOM k),
      ⟨FOMFormula.isFO_isZero _, FOMFormula.isFO_isOne _⟩⟩⟩

theorem realize_csaOutActFOM (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    {n : ℕ} (hn : 0 < n) (isC : Bool) (u : Fin (csaD F) → Fin n) :
    (csaOutActFOM F isC).Realize u ↔
      (2 ≤ n ∧ lexRank (u ∘ csaToBit F) < k * bitWidth n + 1 ∧
        if isC then
          1 ≤ lexRank (u ∘ csaToHeap F) ∧ lexRank (u ∘ csaToHeap F) < 2 ^ (k * bitWidth n) ∧
            lexRank (u ∘ csaToBit F) ≠ 0
        else
          (1 ≤ lexRank (u ∘ csaToHeap F) ∧ lexRank (u ∘ csaToHeap F) < 2 ^ (k * bitWidth n)) ∨
          (lexRank (u ∘ csaToBit F) = 0 ∧
            2 ^ (k * bitWidth n) ≤ lexRank (u ∘ csaToHeap F) ∧
            lexRank (u ∘ csaToHeap F) < 2 ^ (k * bitWidth n + 1) ∧
            validLeaf n k (lexRank (u ∘ csaToHeap F) - 2 ^ (k * bitWidth n)))) := by
  unfold csaOutActFOM
  by_cases hn2 : 2 ≤ n
  · cases isC with
    | true =>
        simp only [↓reduceIte, FOMFormula.realize_and, FOMFormula.realize_not,
          FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2, true_and,
          realize_csaLtWFOM hn2 hk, realize_csaInternalFOM hn2 hk, realize_tupleIsZeroFOM hn]
        tauto
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, FOMFormula.realize_and, FOMFormula.realize_or,
          FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2, true_and,
          realize_csaLtWFOM hn2 hk, realize_csaInternalFOM hn2 hk, realize_tupleIsZeroFOM hn,
          realize_csaValidLeafFOM hn2 hk]
  · cases isC <;> simp [FOMFormula.realize_and, FOMFormula.realize_relabel,
      realize_isGeTwoFOM hn, hn2]

theorem realize_csaFaActFOM (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    {n : ℕ} (hn : 0 < n) (u : Fin (csaD F) → Fin n) :
    (csaFaActFOM F).Realize u ↔
      (2 ≤ n ∧ 1 ≤ lexRank (u ∘ csaToHeap F) ∧ lexRank (u ∘ csaToHeap F) < 2 ^ (k * bitWidth n) ∧
        lexRank (u ∘ csaToBit F) < k * bitWidth n + 1) := by
  unfold csaFaActFOM
  by_cases hn2 : 2 ≤ n
  · simp only [FOMFormula.realize_and, FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2,
      true_and, realize_csaInternalFOM hn2 hk, realize_csaLtWFOM hn2 hk]
    tauto
  · simp [FOMFormula.realize_and, FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2]

theorem realize_csaRootActFOM (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    {n : ℕ} (hn : 0 < n) (u : Fin (csaD F) → Fin n) :
    (csaRootActFOM F).Realize u ↔
      (2 ≤ n ∧ lexRank (u ∘ csaToBit F) < k * bitWidth n + 1 ∧ (u (csaSelIdx F)).val < 2) := by
  unfold csaRootActFOM
  by_cases hn2 : 2 ≤ n
  · simp only [FOMFormula.realize_and, FOMFormula.realize_or, FOMFormula.realize_relabel,
      realize_isGeTwoFOM hn, hn2, true_and, realize_csaLtWFOM hn2 hk,
      FOMFormula.realize_isZero, FOMFormula.realize_isOne]
    omega
  · simp [FOMFormula.realize_and, FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2]

/-- Pure FO formula deciding the gate kind of tag `t` in the CSA reduction circuit. -/
noncomputable def csaKindFormula (F : UniformBoolNC1MultiFamily (m + k) P)
    (t : Fin (F.tags + 24)) (g : BoolNC1GateKind) : FOMFormula emptyLanguage (Fin (csaD F)) :=
  match csaTagEquiv F t with
  | .inl s => (F.kindFormula s g).relabel (csaToOld F)
  | .inr (.out isC) =>
      if g = .and then csaOutActFOM F isC
      else if g = .const false then FOMFormula.not (csaOutActFOM F isC)
      else .bot
  | .inr (.fa _ q) =>
      if g = faKind q then csaFaActFOM F
      else if g = .const false then FOMFormula.not (csaFaActFOM F)
      else .bot
  | .inr .zero => if g = .const false then .top else .bot
  | .inr .root =>
      if g = .and then csaRootActFOM F
      else if g = .const false then FOMFormula.not (csaRootActFOM F)
      else .bot

theorem csa_kind_isFO (F : UniformBoolNC1MultiFamily (m + k) P)
    (t : Fin (F.tags + 24)) (g : BoolNC1GateKind) :
    FOMFormula.IsFO (csaKindFormula F t g) := by
  unfold csaKindFormula
  cases csaTagEquiv F t with
  | inl s => exact FOMFormula.isFO_relabel _ _ (F.kind_isFO s g)
  | inr c => cases c with
    | out isC => dsimp only; split_ifs <;> [exact isFO_csaOutActFOM F isC;
        exact isFO_csaOutActFOM F isC; exact FOMFormula.isFO_bot]
    | fa _ q => dsimp only; split_ifs <;> [exact isFO_csaFaActFOM F;
        exact isFO_csaFaActFOM F; exact FOMFormula.isFO_bot]
    | zero => dsimp only; split_ifs <;> simp
    | root => dsimp only; split_ifs <;> [exact isFO_csaRootActFOM F;
        exact isFO_csaRootActFOM F; exact FOMFormula.isFO_bot]

theorem csa_kind_spec (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    (n : ℕ) (hn : 0 < n) (t : Fin (F.tags + 24)) (g : BoolNC1GateKind) (u : Fin (csaD F) → Fin n) :
    (csaCirc hk F n hn).kind (t, u) = g ↔ FOMFormula.Realize (csaKindFormula F t g) u := by
  classical
  unfold csaKindFormula
  cases h : csaTagEquiv F t with
  | inl s =>
      by_cases hn2 : 2 ≤ n <;>
        simpa [csaCirc, csaKindGe2, hn2, h, FOMFormula.realize_relabel] using
          F.kind_spec n hn s g (u ∘ csaToOld F)
  | inr c => cases c with
    | out isC =>
        have hact := realize_csaOutActFOM hk F hn isC u
        have hkind_eq : (csaCirc hk F n hn).kind (t, u) =
            if (csaOutActFOM F isC).Realize u then BoolNC1GateKind.and else .const false := by
          rw [hact]
          by_cases hn2 : 2 ≤ n
          · simp only [csaCirc, csaKindGe2, hn2, ↓reduceDIte, h, true_and]
            cases isC
            · by_cases hj : lexRank (u ∘ csaToBit F) < k * bitWidth n + 1
              · simp only [hj, true_and, ↓reduceIte]
                by_cases hr : 1 ≤ lexRank (u ∘ csaToHeap F) ∧
                    lexRank (u ∘ csaToHeap F) < 2 ^ (k * bitWidth n)
                · simp [hr]
                · by_cases hl : 2 ^ (k * bitWidth n) ≤ lexRank (u ∘ csaToHeap F) ∧
                      lexRank (u ∘ csaToHeap F) < 2 ^ (k * bitWidth n + 1)
                  · by_cases hj0 : lexRank (u ∘ csaToBit F) = 0
                    · by_cases hv :
                          validLeaf n k (lexRank (u ∘ csaToHeap F) - 2 ^ (k * bitWidth n)) <;>
                        simp [hr, hl, hj0, hv]
                    · simp [hr, hl, hj0]
                  · simp only [Bool.false_eq_true, ↓reduceIte, hr, hl, false_or]
                    have hneg : ¬ (lexRank (u ∘ csaToBit F) = 0 ∧
                        2 ^ (k * bitWidth n) ≤ lexRank (u ∘ csaToHeap F) ∧
                        lexRank (u ∘ csaToHeap F) < 2 ^ (k * bitWidth n + 1) ∧
                        validLeaf n k (lexRank (u ∘ csaToHeap F) - 2 ^ (k * bitWidth n))) :=
                      fun ⟨_, h2, h3, _⟩ => hl ⟨h2, h3⟩
                    simp only [hneg, ↓reduceIte]
              · simp [hj]
            · by_cases hj : lexRank (u ∘ csaToBit F) < k * bitWidth n + 1
              · simp only [hj, true_and, ↓reduceIte]
                by_cases hr : 1 ≤ lexRank (u ∘ csaToHeap F) ∧
                    lexRank (u ∘ csaToHeap F) < 2 ^ (k * bitWidth n)
                · by_cases hj0 : lexRank (u ∘ csaToBit F) = 0 <;> simp [hr, hj0]
                · have hneg : ¬ (1 ≤ lexRank (u ∘ csaToHeap F) ∧
                      lexRank (u ∘ csaToHeap F) < 2 ^ (k * bitWidth n) ∧
                      lexRank (u ∘ csaToBit F) ≠ 0) := fun h => hr ⟨h.1, h.2.1⟩
                  simp [hr, hneg]
              · simp [hj]
          · simp [csaCirc, hn2, h]
        rw [hkind_eq]
        by_cases hA : (csaOutActFOM F isC).Realize u
        · simp only [hA, ↓reduceIte]
          by_cases hg1 : g = .and
          · subst hg1; simp [hA]
          · by_cases hg2 : g = .const false
            · subst hg2; simp [hA]
            · simp [hg1, hg2, Ne.symm hg1]
        · simp only [hA, ↓reduceIte]
          by_cases hg1 : g = .and
          · subst hg1; simp [hA]
          · by_cases hg2 : g = .const false
            · subst hg2; simp [hA]
            · simp [hg1, hg2, Ne.symm hg2]
    | fa _ q =>
        have hne : faKind q ≠ .const false := faKind_ne_const_false q
        have hact := realize_csaFaActFOM hk F hn u
        have hkind_eq : (csaCirc hk F n hn).kind (t, u) =
            if (csaFaActFOM F).Realize u then faKind q else .const false := by
          rw [hact]
          by_cases hn2 : 2 ≤ n <;> simp [csaCirc, csaKindGe2, hn2, h]
        rw [hkind_eq]
        by_cases hA : (csaFaActFOM F).Realize u
        · simp only [hA, ↓reduceIte]
          by_cases hg1 : g = faKind q
          · subst hg1; simp [hA]
          · by_cases hg2 : g = .const false
            · subst hg2; simp [hg1, hA, hne]
            · simp [hg1, hg2, Ne.symm hg1]
        · simp only [hA, ↓reduceIte]
          by_cases hg1 : g = faKind q
          · subst hg1; simp [hA, hne.symm]
          · by_cases hg2 : g = .const false
            · subst hg2; simp [hg1, hA]
            · simp [hg1, hg2, Ne.symm hg2]
    | zero =>
        by_cases hn2 : 2 ≤ n <;>
          (simp only [csaCirc, csaKindGe2, hn2, ↓reduceDIte, h];
           by_cases hg : g = .const false <;> simp [hg, eq_comm])
    | root =>
        have hact := realize_csaRootActFOM hk F hn u
        have hkind_eq : (csaCirc hk F n hn).kind (t, u) =
            if (csaRootActFOM F).Realize u then .and else .const false := by
          rw [hact]
          by_cases hn2 : 2 ≤ n <;> simp [csaCirc, csaKindGe2, hn2, h]
        rw [hkind_eq]
        by_cases hA : (csaRootActFOM F).Realize u
        · simp only [hA, ↓reduceIte]
          by_cases hg1 : g = .and
          · subst hg1; simp [hA]
          · by_cases hg2 : g = .const false
            · subst hg2; simp [hA]
            · simp [hg1, hg2, Ne.symm hg1]
        · simp only [hA, ↓reduceIte]
          by_cases hg1 : g = .and
          · subst hg1; simp [hA]
          · by_cases hg2 : g = .const false
            · subst hg2; simp [hA]
            · simp [hg1, hg2, Ne.symm hg2]

/-- Pure FO formula deciding the input-wire position of tag `t` in the CSA reduction circuit. -/
noncomputable def csaInputFormula (F : UniformBoolNC1MultiFamily (m + k) P)
    (t : Fin (F.tags + 24)) : FOMFormula emptyLanguage (Fin (csaD F) ⊕ Fin 1) :=
  match csaTagEquiv F t with
  | .inl s => (F.inputFormula s).relabel (Sum.map (csaToOld F) id)
  | .inr _ => .bot

theorem csa_input_isFO (F : UniformBoolNC1MultiFamily (m + k) P) (t : Fin (F.tags + 24)) :
    FOMFormula.IsFO (csaInputFormula F t) := by
  unfold csaInputFormula
  cases csaTagEquiv F t with
  | inl s => exact FOMFormula.isFO_relabel _ _ (F.input_isFO s)
  | inr _ => exact FOMFormula.isFO_bot

theorem csa_input_spec (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    (n : ℕ) (hn : 0 < n) (t : Fin (F.tags + 24)) (u : Fin (csaD F) → Fin n) (i : Fin n)
    (hki : (csaCirc hk F n hn).kind (t, u) = .input) :
    (csaCirc hk F n hn).inputPos (t, u) = i ↔
      FOMFormula.Realize (csaInputFormula F t) (Sum.elim u fun _ => i) := by
  unfold csaInputFormula
  cases h : csaTagEquiv F t with
  | inl s =>
      have hc : (Sum.elim u (fun _ : Fin 1 => i) ∘ Sum.map (csaToOld F) id) =
          Sum.elim (u ∘ csaToOld F) (fun _ => i) := by funext z; cases z <;> rfl
      by_cases hn2 : 2 ≤ n <;>
        (simp only [csaCirc, csaKindGe2, hn2, ↓reduceDIte, h] at hki ⊢;
         rw [FOMFormula.realize_relabel, hc]; exact F.input_spec n hn s (u ∘ csaToOld F) i hki)
  | inr c =>
      have hbot := (csa_kind_spec hk F n hn t .input u).mp hki
      cases c with
      | out _ | zero | root => simp [csaKindFormula, h] at hbot
      | fa _ q =>
          have hni : faKind q ≠ .input := faKind_ne_input q
          simp [csaKindFormula, h, hni.symm] at hbot

/-! #### Explicit reduction equations for `csaCirc` on `n ≥ 2` and `n = 1` -/

theorem csaCirc_kind_ge2 (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    {n : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n) (g : Fin (F.tags + 24) × (Fin (csaD F) → Fin n)) :
    (csaCirc hk F n hn).kind g =
      match csaTagEquiv F g.1 with
      | .inl s => (F.circuit n hn).kind (s, g.2 ∘ csaToOld F)
      | .inr (.out isC) =>
          let r := lexRank (g.2 ∘ csaToHeap F)
          let j := lexRank (g.2 ∘ csaToBit F)
          if j < k * bitWidth n + 1 then
            if 1 ≤ r ∧ r < 2 ^ (k * bitWidth n) then
              if isC then (if j = 0 then .const false else .and) else .and
            else if 2 ^ (k * bitWidth n) ≤ r ∧ r < 2 ^ (k * bitWidth n + 1) then
              if !isC ∧ j = 0 ∧ validLeaf n k (r - 2 ^ (k * bitWidth n)) then .and else .const false
            else .const false
          else .const false
      | .inr (.fa _ q) =>
          let r := lexRank (g.2 ∘ csaToHeap F)
          let j := lexRank (g.2 ∘ csaToBit F)
          if 1 ≤ r ∧ r < 2 ^ (k * bitWidth n) ∧ j < k * bitWidth n + 1 then faKind q
          else .const false
      | .inr .zero => .const false
      | .inr .root =>
          if lexRank (g.2 ∘ csaToBit F) < k * bitWidth n + 1 ∧ (g.2 (csaSelIdx F)).val < 2 then
            .and
          else .const false := by
  simp only [csaCirc, csaKindGe2, hn2, ↓reduceDIte]; rfl

theorem csaCirc_child_ge2 (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    {n : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n)
    (g : Fin (F.tags + 24) × (Fin (csaD F) → Fin n)) (p : Fin 2) :
    (csaCirc hk F n hn).child g p =
      let L := k * bitWidth n
      let W := L + 1
      have hcube : 2 ^ (L + 1) < n ^ csaH k := two_pow_csaL_succ_lt hn2 hk
      have hWlt : W < n ^ csaH k := csaW_lt hn2 hk
      have h1lt : 1 < n ^ csaH k := by
        have : 1 < 2 ^ (L + 1) := by have := Nat.one_le_pow L 2 (by decide); rw [pow_succ]; omega
        omega
      match csaTagEquiv F g.1 with
      | .inl s =>
          let ch := (F.circuit n hn).child (s, g.2 ∘ csaToOld F) p
          ((csaTagEquiv F).symm (.inl ch.1), padTuple (d := csaD F) hn ch.2)
      | .inr (.out isC) =>
          let r := lexRank (g.2 ∘ csaToHeap F)
          let j := lexRank (g.2 ∘ csaToBit F)
          if hj : j < W then
            if hr : 1 ≤ r ∧ r < 2 ^ L then
              if isC then
                if _hj0 : j = 0 then g
                else (csaTag F (.fa true 5), csaMkTuple F hn (g.2 ∘ csaToFree F)
                  (lexEquiv.symm ⟨j - 1, by omega⟩) (g.2 ∘ csaToHeap F))
              else
                (csaTag F (.fa true 9), csaMkTuple F hn (g.2 ∘ csaToFree F)
                  (g.2 ∘ csaToBit F) (g.2 ∘ csaToHeap F))
            else if _hl : 2 ^ L ≤ r ∧ r < 2 ^ (L + 1) then
              if hv : !isC ∧ j = 0 ∧ validLeaf n k (r - 2 ^ L) then
                ((csaTagEquiv F).symm (.inl F.outTag),
                  padTuple (d := csaD F) hn
                    (Fin.append (g.2 ∘ csaToFree F) (decodeLeaf n k (r - 2 ^ L) hv.2.2)))
              else g
            else g
          else g
      | .inr (.fa stage2 q) =>
          let r := lexRank (g.2 ∘ csaToHeap F)
          let j := lexRank (g.2 ∘ csaToBit F)
          if hr : 1 ≤ r ∧ r < 2 ^ L ∧ j < W then
            have h2r : 2 * r < n ^ csaH k := by rw [pow_succ] at hcube; omega
            have h2r1 : 2 * r + 1 < n ^ csaH k := by rw [pow_succ] at hcube; omega
            if stage2 then
              match faChild q p with
              | .inA =>
                  (csaTag F (.fa false 9), csaMkTuple F hn (g.2 ∘ csaToFree F)
                    (g.2 ∘ csaToBit F) (g.2 ∘ csaToHeap F))
              | .inB =>
                  (csaTag F (.out true), csaMkTuple F hn (g.2 ∘ csaToFree F)
                    (g.2 ∘ csaToBit F) (lexEquiv.symm ⟨2 * r + 1, h2r1⟩))
              | .inC =>
                  if j = 0 then
                    (csaTag F .zero, csaMkTuple F hn (g.2 ∘ csaToFree F)
                      (g.2 ∘ csaToBit F) (g.2 ∘ csaToHeap F))
                  else
                    (csaTag F (.fa false 5), csaMkTuple F hn (g.2 ∘ csaToFree F)
                      (lexEquiv.symm ⟨j - 1, by omega⟩) (g.2 ∘ csaToHeap F))
              | .internal q' =>
                  (csaTag F (.fa true q'), csaMkTuple F hn (g.2 ∘ csaToFree F)
                    (g.2 ∘ csaToBit F) (g.2 ∘ csaToHeap F))
            else
              match faChild q p with
              | .inA =>
                  (csaTag F (.out false), csaMkTuple F hn (g.2 ∘ csaToFree F)
                    (g.2 ∘ csaToBit F) (lexEquiv.symm ⟨2 * r, h2r⟩))
              | .inB =>
                  (csaTag F (.out true), csaMkTuple F hn (g.2 ∘ csaToFree F)
                    (g.2 ∘ csaToBit F) (lexEquiv.symm ⟨2 * r, h2r⟩))
              | .inC =>
                  (csaTag F (.out false), csaMkTuple F hn (g.2 ∘ csaToFree F)
                    (g.2 ∘ csaToBit F) (lexEquiv.symm ⟨2 * r + 1, h2r1⟩))
              | .internal q' =>
                  (csaTag F (.fa false q'), csaMkTuple F hn (g.2 ∘ csaToFree F)
                    (g.2 ∘ csaToBit F) (g.2 ∘ csaToHeap F))
          else g
      | .inr .zero => g
      | .inr .root =>
          let j := lexRank (g.2 ∘ csaToBit F)
          let sel := (g.2 (csaSelIdx F)).val
          if j < W ∧ sel < 2 then
            (csaTag F (.out (sel = 1)), csaMkTuple F hn (g.2 ∘ csaToFree F)
              (g.2 ∘ csaToBit F) (lexEquiv.symm ⟨1, h1lt⟩))
          else g := by
  simp only [csaCirc, csaChildGe2, csaChildFaS0, csaChildFaS1, hn2, ↓reduceDIte]; rfl

theorem csaCirc_kind_n1 (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    {n : ℕ} (hn : 0 < n) (hn2 : ¬ 2 ≤ n) (g : Fin (F.tags + 24) × (Fin (csaD F) → Fin n)) :
    (csaCirc hk F n hn).kind g =
      match csaTagEquiv F g.1 with
      | .inl s => (F.circuit n hn).kind (s, g.2 ∘ csaToOld F)
      | .inr _ => .const false := by
  simp only [csaCirc, hn2, ↓reduceDIte]; rfl

theorem csaCirc_child_n1 (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    {n : ℕ} (hn : 0 < n) (hn2 : ¬ 2 ≤ n) (g : Fin (F.tags + 24) × (Fin (csaD F) → Fin n))
    (p : Fin 2) :
    (csaCirc hk F n hn).child g p =
      match csaTagEquiv F g.1 with
      | .inl s =>
          let ch := (F.circuit n hn).child (s, g.2 ∘ csaToOld F) p
          ((csaTagEquiv F).symm (.inl ch.1), padTuple (d := csaD F) hn ch.2)
      | .inr _ => g := by
  simp only [csaCirc, hn2, ↓reduceDIte]; rfl

theorem csaCirc_inputPos (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    {n : ℕ} (hn : 0 < n) (g : Fin (F.tags + 24) × (Fin (csaD F) → Fin n)) :
    (csaCirc hk F n hn).inputPos g =
      match csaTagEquiv F g.1 with
      | .inl s => (F.circuit n hn).inputPos (s, g.2 ∘ csaToOld F)
      | .inr _ => ⟨0, hn⟩ := by
  by_cases hn2 : 2 ≤ n <;> (simp only [csaCirc, hn2, ↓reduceDIte]; rfl)

theorem csaCirc_depth_le (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    {n : ℕ} (hn : 0 < n) :
    (csaCirc hk F n hn).depth ≤ (F.circuit n hn).depth + 13 * (k * bitWidth n) + 2 := by
  unfold csaCirc; split_ifs <;> dsimp only <;> omega

theorem csaCirc_level_old_ge2 (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    {n : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n) (g : Fin (F.tags + 24) × (Fin (csaD F) → Fin n))
    {s : Fin F.tags} (hs : csaTagEquiv F g.1 = .inl s) :
    ((csaCirc hk F n hn).level g).val = ((F.circuit n hn).level (s, g.2 ∘ csaToOld F)).val := by
  have hL : ∀ {p : Prop} [Decidable p]
      {a : p → BoolNC1Circuit (Fin (F.tags + 24) × (Fin (csaD F) → Fin n)) n}
      {b : ¬ p → BoolNC1Circuit (Fin (F.tags + 24) × (Fin (csaD F) → Fin n)) n} (hp : p),
      ((dite p a b).level g).val = ((a hp).level g).val := by
    intro p hdec a b hp; cases hdec with | isFalse h => exact absurd hp h | isTrue _ => rfl
  unfold csaCirc; dsimp only; rw [hL hn2]; simp [csaLevelGe2, hs]

end CSACirc

end UniformBoolNC1MultiFamily

end Papers.arxiv_1704_08705
