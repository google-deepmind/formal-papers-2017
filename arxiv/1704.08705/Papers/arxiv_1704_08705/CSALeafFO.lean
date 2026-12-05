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

public import Papers.arxiv_1704_08705.TupleBitFO

/-!
# Leaf Bit-Slice Encoding and Pure `IsFO` Formulas for `NC¹` Majority Trees

For any `k ≥ 1` and domain size `n ≥ 2`, sets `H = 2 * k + 2`, `L = k * bitWidth n`, and
`W = L + 1`. Provides:
- Arithmetic bounds showing `2 ^ (L + 1) < n ^ H`, `W < n ^ H`, and `n ^ k / 2 + 1 < 2 ^ W`;
- Bijective `B`-bit slice encoding/decoding between `{idx < 2 ^ L // validLeaf n k idx}` and
  `Fin k → Fin n` (`sliceCoord`, `validLeaf`, `decodeLeaf`, `encodeTuple`,
  `count_validLeaf_eq_card`);
- Pure `IsFO` formulas recognizing `L`, `W`, `2 ^ L`, `2 ^ (L + 1)`, internal CSA heap nodes,
  and valid decoded leaf tuples (`csaValidLeafCoordFOM`, `csaValidLeafFOM`).
-/

public section

namespace Papers.arxiv_1704_08705

open Cslib.Logic.FO.Ordered (lexEquiv lexRank)

/-! ### Dimension and range bounds for `H = 2 * k + 2` -/

theorem two_pow_mul_bitWidth_lt {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    2 ^ (k * bitWidth n) < n ^ (2 * k) := by
  have h1 : 2 ^ bitWidth n < 2 * n := two_pow_bitWidth_lt hn
  have h2 : 2 * n ≤ n ^ 2 := by rw [pow_two]; nlinarith
  have hlt : 2 ^ bitWidth n < n ^ 2 := lt_of_lt_of_le h1 h2
  rw [mul_comm k (bitWidth n), pow_mul, pow_mul]
  exact Nat.pow_lt_pow_left hlt (by omega : k ≠ 0)

theorem two_pow_csaL_succ_lt {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    2 ^ (k * bitWidth n + 1) < n ^ (2 * k + 2) := by
  have h1 := two_pow_mul_bitWidth_lt hn hk
  have h2 : 2 * n ^ (2 * k) ≤ n ^ (2 * k + 1) := by
    rw [pow_succ, mul_comm (n ^ (2 * k)) n]
    exact Nat.mul_le_mul_right _ hn
  have h3 : n ^ (2 * k + 1) < n ^ (2 * k + 2) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  rw [pow_succ, mul_comm _ 2]
  omega

theorem csaW_lt {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    k * bitWidth n + 1 < n ^ (2 * k + 2) := by
  have h1 : k * bitWidth n < 2 ^ (k * bitWidth n) := Nat.lt_two_pow_self
  have h2 := two_pow_csaL_succ_lt hn hk
  rw [pow_succ] at h2
  omega

theorem csaT_lt_two_pow_W {n k : ℕ} (hn : 2 ≤ n) :
    n ^ k / 2 + 1 < 2 ^ (k * bitWidth n + 1) := by
  have h1 : n ^ k ≤ 2 ^ (k * bitWidth n) := by
    rw [mul_comm k (bitWidth n), pow_mul]
    exact Nat.pow_le_pow_left (le_two_pow_bitWidth hn) k
  have hpos : 1 ≤ 2 ^ (k * bitWidth n) := Nat.one_le_pow _ _ (by decide)
  rw [pow_succ]
  omega

theorem csaT_lt {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    n ^ k / 2 + 1 < n ^ (2 * k + 2) := by
  have h1 : n ^ k < n ^ (2 * k + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
  have h2 : n ^ k / 2 < n ^ k := Nat.div_lt_self (Nat.pow_pos (by omega)) (by decide)
  omega

/-! ### `B`-bit slice decoding of `Fin k → Fin n` from `[0, 2 ^ (k * B))` -/

/-- The `p`-th `bitWidth n`-bit slice of natural number `idx`. -/
@[expose] def sliceCoord (n idx p : ℕ) : ℕ :=
  (idx / 2 ^ (p * bitWidth n)) % 2 ^ bitWidth n

/-- Leaf index `idx` is valid iff all `k` of its `bitWidth n`-bit slices are `< n`. -/
@[expose] def validLeaf (n k idx : ℕ) : Prop :=
  ∀ p : Fin k, sliceCoord n idx p.val < n

instance instDecidableValidLeaf (n k idx : ℕ) : Decidable (validLeaf n k idx) :=
  Fintype.decidableForallFintype

/-- Decode a valid leaf index into a `k`-tuple of positions in `Fin n`. -/
@[expose] def decodeLeaf (n k idx : ℕ) (h : validLeaf n k idx) : Fin k → Fin n :=
  fun p => ⟨sliceCoord n idx p.val, h p⟩

theorem decodeLeaf_apply (n k idx : ℕ) (h : validLeaf n k idx) (p : Fin k) :
    decodeLeaf n k idx h p = ⟨sliceCoord n idx p.val, h p⟩ := by rfl

/-- Encode a `k`-tuple `xs : Fin k → Fin n` in base `2 ^ bitWidth n`. -/
@[expose] def encodeTuple {n k : ℕ} (xs : Fin k → Fin n) : ℕ :=
  ∑ p : Fin k, (xs p).val * 2 ^ (p.val * bitWidth n)

private theorem testBit_sliceCoord (n idx p b : ℕ) :
    (sliceCoord n idx p).testBit b =
      if b < bitWidth n then idx.testBit (p * bitWidth n + b) else false := by
  unfold sliceCoord
  rw [Nat.testBit_mod_two_pow]
  by_cases hb : b < bitWidth n
  · simp only [hb, decide_true, Bool.true_and, ↓reduceIte]
    rw [Nat.testBit_div_two_pow, Nat.add_comm]
  · simp [hb]

theorem eq_sliceCoord_iff_testBit {n : ℕ} (hn : 2 ≤ n) (idx p : ℕ) (c : Fin n) :
    c.val = sliceCoord n idx p ↔
      ∀ b < bitWidth n, c.val.testBit b = idx.testBit (p * bitWidth n + b) := by
  have hle : n ≤ 2 ^ bitWidth n := le_two_pow_bitWidth hn
  constructor
  · intro h b hb
    simp [h, testBit_sliceCoord, hb]
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro b
    rw [testBit_sliceCoord]
    by_cases hb : b < bitWidth n
    · simp only [hb, ↓reduceIte]; exact hall b hb
    · simp only [hb, ↓reduceIte]
      have hpow : 2 ^ bitWidth n ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le c.isLt (hle.trans hpow))

private theorem encodeTuple_lt_aux (n : ℕ) (hn : 2 ≤ n) :
    ∀ (k : ℕ) (xs : Fin k → Fin n), encodeTuple xs < 2 ^ (k * bitWidth n)
  | 0, _ => by simp [encodeTuple]
  | k + 1, xs => by
      have ih := encodeTuple_lt_aux n hn k (fun p => xs p.castSucc)
      have hlast : (xs (Fin.last k)).val < 2 ^ bitWidth n :=
        lt_of_lt_of_le (xs (Fin.last k)).isLt (le_two_pow_bitWidth hn)
      have hsum : encodeTuple xs = encodeTuple (fun p : Fin k => xs p.castSucc) +
          (xs (Fin.last k)).val * 2 ^ (k * bitWidth n) := by
        simp [encodeTuple, Fin.sum_univ_castSucc]
      rw [hsum, Nat.succ_mul, pow_add]
      have hmul : (xs (Fin.last k)).val * 2 ^ (k * bitWidth n) + 2 ^ (k * bitWidth n) ≤
          2 ^ (k * bitWidth n) * 2 ^ bitWidth n := by
        have h1 : (xs (Fin.last k)).val + 1 ≤ 2 ^ bitWidth n := hlast
        calc (xs (Fin.last k)).val * 2 ^ (k * bitWidth n) + 2 ^ (k * bitWidth n)
            = ((xs (Fin.last k)).val + 1) * 2 ^ (k * bitWidth n) := by ring
          _ ≤ 2 ^ bitWidth n * 2 ^ (k * bitWidth n) := Nat.mul_le_mul_right _ h1
          _ = 2 ^ (k * bitWidth n) * 2 ^ bitWidth n := mul_comm _ _
      omega

theorem encodeTuple_lt {n k : ℕ} (hn : 2 ≤ n) (xs : Fin k → Fin n) :
    encodeTuple xs < 2 ^ (k * bitWidth n) :=
  encodeTuple_lt_aux n hn k xs

private theorem testBit_encodeTuple_aux (n : ℕ) (hn : 2 ≤ n) :
    ∀ (k : ℕ) (xs : Fin k → Fin n) (p : Fin k) (b : ℕ), b < bitWidth n →
      (encodeTuple xs).testBit (p.val * bitWidth n + b) = (xs p).val.testBit b
  | 0, _, p, _, _ => p.elim0
  | k + 1, xs, p, b, hb => by
      have hsum : encodeTuple xs = encodeTuple (fun i : Fin k => xs i.castSucc) +
          (xs (Fin.last k)).val * 2 ^ (k * bitWidth n) := by
        simp [encodeTuple, Fin.sum_univ_castSucc]
      have hlow_lt := encodeTuple_lt_aux n hn k (fun i : Fin k => xs i.castSucc)
      rw [hsum]
      refine Fin.lastCases ?_ (fun q => ?_) p
      · simp only [Fin.val_last]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ (k * bitWidth n + b) = 2 ^ (k * bitWidth n) * 2 ^ b := pow_add _ _ _
        have hdiv : (encodeTuple (fun i : Fin k => xs i.castSucc) +
            (xs (Fin.last k)).val * 2 ^ (k * bitWidth n)) / 2 ^ (k * bitWidth n) =
            (xs (Fin.last k)).val := by
          rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
            Nat.div_eq_of_lt hlow_lt, zero_add]
        rw [hpow, ← Nat.div_div_eq_div_mul, hdiv]
      · simp only [Fin.val_castSucc]
        have hlt_exp : q.val * bitWidth n + b < k * bitWidth n := by
          have hq : q.val + 1 ≤ k := q.isLt
          have hmul : (q.val + 1) * bitWidth n ≤ k * bitWidth n := Nat.mul_le_mul_right _ hq
          rw [Nat.add_mul, one_mul] at hmul
          omega
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ (k * bitWidth n) =
            2 ^ (k * bitWidth n - (q.val * bitWidth n + b)) * 2 ^ (q.val * bitWidth n + b) := by
          rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt_exp)]
        have heven : 2 ∣ 2 ^ (k * bitWidth n - (q.val * bitWidth n + b)) := by
          have hsub : k * bitWidth n - (q.val * bitWidth n + b) =
              (k * bitWidth n - (q.val * bitWidth n + b) - 1) + 1 := by omega
          rw [hsub, pow_succ]; exact dvd_mul_left 2 _
        obtain ⟨t, ht⟩ := heven
        have hmul_eq : (xs (Fin.last k)).val * 2 ^ (k * bitWidth n) =
            ((xs (Fin.last k)).val * (2 * t)) * 2 ^ (q.val * bitWidth n + b) := by
          rw [hpow, ht]; ring
        rw [hmul_eq, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
        have hmod : (encodeTuple (fun i : Fin k => xs i.castSucc) / 2 ^ (q.val * bitWidth n + b) +
            (xs (Fin.last k)).val * (2 * t)) % 2 =
            (encodeTuple (fun i : Fin k => xs i.castSucc) / 2 ^ (q.val * bitWidth n + b)) % 2 := by
          have : (xs (Fin.last k)).val * (2 * t) = ((xs (Fin.last k)).val * t) * 2 := by ring
          rw [this, Nat.add_mul_mod_self_right]
        rw [hmod, ← Nat.testBit_eq_decide_div_mod_eq]
        exact testBit_encodeTuple_aux n hn k (fun i => xs i.castSucc) q b hb

theorem sliceCoord_encodeTuple {n k : ℕ} (hn : 2 ≤ n) (xs : Fin k → Fin n) (p : Fin k) :
    sliceCoord n (encodeTuple xs) p.val = (xs p).val := by
  symm
  rw [eq_sliceCoord_iff_testBit hn]
  intro b hb
  exact (testBit_encodeTuple_aux n hn k xs p b hb).symm

theorem validLeaf_encodeTuple {n k : ℕ} (hn : 2 ≤ n) (xs : Fin k → Fin n) :
    validLeaf n k (encodeTuple xs) := fun p => by
  rw [sliceCoord_encodeTuple hn]; exact (xs p).isLt

theorem decodeLeaf_encodeTuple {n k : ℕ} (hn : 2 ≤ n) (xs : Fin k → Fin n) :
    decodeLeaf n k (encodeTuple xs) (validLeaf_encodeTuple hn xs) = xs := by
  funext p; exact Fin.ext (sliceCoord_encodeTuple hn xs p)

theorem encodeTuple_decodeLeaf {n k idx : ℕ} (hn : 2 ≤ n) (hidx : idx < 2 ^ (k * bitWidth n))
    (hval : validLeaf n k idx) :
    encodeTuple (decodeLeaf n k idx hval) = idx := by
  apply Nat.eq_of_testBit_eq
  intro e
  by_cases he : e < k * bitWidth n
  · have hBpos := bitWidth_pos n
    let p : Fin k := ⟨e / bitWidth n, (Nat.div_lt_iff_lt_mul hBpos).mpr he⟩
    let b : ℕ := e % bitWidth n
    have hb : b < bitWidth n := Nat.mod_lt e hBpos
    have heq : p.val * bitWidth n + b = e := by
      dsimp [p, b]; rw [mul_comm]; exact Nat.div_add_mod e (bitWidth n)
    rw [← heq, testBit_encodeTuple_aux n hn k _ p b hb]
    dsimp [decodeLeaf]
    rw [testBit_sliceCoord]
    simp [hb]
  · have hpow : 2 ^ (k * bitWidth n) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (encodeTuple_lt hn _) hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hidx hpow)]

/-- Counting valid leaves `idx < 2 ^ (k * bitWidth n)` satisfying `Q (decodeLeaf idx)` equals
`TC0Circuit.cardPred Q`. -/
theorem count_validLeaf_eq_card {n k : ℕ} (hn : 2 ≤ n) (Q : (Fin k → Fin n) → Prop) :
    (∑ idx ∈ Finset.range (2 ^ (k * bitWidth n)),
      if h : validLeaf n k idx then
        if @decide (Q (decodeLeaf n k idx h)) (Classical.propDecidable _) then 1 else 0
      else 0) = TC0Circuit.cardPred Q := by
  classical
  rw [TC0Circuit.cardPred_eq_filter_card]
  have hcard : (Finset.univ.filter Q).card =
      ∑ xs : Fin k → Fin n, if Q xs then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
  rw [hcard]
  have hfilt : (∑ idx ∈ Finset.range (2 ^ (k * bitWidth n)),
      if h : validLeaf n k idx then
        if @decide (Q (decodeLeaf n k idx h)) (Classical.propDecidable _) then 1 else 0
      else 0) =
      ∑ idx ∈ (Finset.range (2 ^ (k * bitWidth n))).filter (validLeaf n k),
        if h : validLeaf n k idx then
          if @decide (Q (decodeLeaf n k idx h)) (Classical.propDecidable _) then 1 else 0
        else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun idx _ => ?_
    by_cases hv : validLeaf n k idx <;> simp [hv]
  rw [hfilt]
  symm
  refine Finset.sum_nbij' (fun xs => encodeTuple xs)
    (fun idx => if h : validLeaf n k idx then decodeLeaf n k idx h else fun _ => ⟨0, by omega⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro xs _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (encodeTuple_lt hn xs),
      validLeaf_encodeTuple hn xs⟩
  · intro _ _; exact Finset.mem_univ _
  · intro xs _; simp [validLeaf_encodeTuple hn xs, decodeLeaf_encodeTuple hn xs]
  · intro idx hmem
    rcases Finset.mem_filter.mp hmem with ⟨hr, hv⟩
    simp only [hv, ↓reduceDIte]
    exact encodeTuple_decodeLeaf hn (Finset.mem_range.mp hr) hv
  · intro xs _
    simp [validLeaf_encodeTuple hn xs, decodeLeaf_encodeTuple hn xs]

/-! ### Pure `IsFO` formulas on `H = 2 * k + 2`-tuples for CSA heap indexing -/

/-- Pure `IsFO` formula on `Fin H → Fin n` (`H ≥ 1`) expressing `lexRank e = bitWidth n`. -/
noncomputable def isBitWidthTupleFOM (H : ℕ) (hH : 1 ≤ H) : FOMFormula emptyLanguage (Fin H) :=
  FOMFormula.and
    (FOMFormula.iAnd fun i : Fin H =>
      if i.val + 1 = H then FOMFormula.top else FOMFormula.isZero i)
    (isBitWidthFOM.relabel fun _ => ⟨H - 1, by omega⟩)

theorem isFO_isBitWidthTupleFOM (H : ℕ) (hH : 1 ≤ H) : FOMFormula.IsFO (isBitWidthTupleFOM H hH) :=
  ⟨FOMFormula.isFO_iAnd _ fun i => by split_ifs <;> simp,
    FOMFormula.isFO_relabel _ _ isFO_isBitWidthFOM⟩

theorem realize_isBitWidthTupleFOM {n H : ℕ} (hn : 2 ≤ n) (hH : 1 ≤ H) (e : Fin H → Fin n) :
    (isBitWidthTupleFOM H hH).Realize e ↔ lexRank e = bitWidth n := by
  simp only [isBitWidthTupleFOM, FOMFormula.realize_and, FOMFormula.realize_iAnd,
    FOMFormula.realize_relabel]
  have hbw : isBitWidthFOM.Realize (e ∘ fun _ : Fin 1 => (⟨H - 1, by omega⟩ : Fin H)) ↔
      (e ⟨H - 1, by omega⟩).val = bitWidth n := realize_isBitWidthFOM hn _
  rw [hbw]
  let iLast : Fin H := ⟨H - 1, by omega⟩
  constructor
  · rintro ⟨hzeros, hlast⟩
    rw [Cslib.Logic.FO.Ordered.lexRank_apply, Finset.sum_eq_single iLast]
    · have hrev : H - (iLast.val + 1) = 0 := by dsimp [iLast]; omega
      simp [iLast, hlast, hrev]
    · intro i _ hne
      have hne' : i.val + 1 ≠ H := fun heq => hne (Fin.ext (by dsimp [iLast]; omega))
      have hi := hzeros i
      simp only [hne', ↓reduceIte, FOMFormula.realize_isZero] at hi
      simp [hi]
    · intro hnot; exact absurd (Finset.mem_univ iLast) hnot
  · intro hr
    have hlt := bitWidth_lt hn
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
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i.val + 1 = H
      · simp [hi]
      · simp [hi, hzeros i hi]
    · rw [Cslib.Logic.FO.Ordered.lexRank_apply, Finset.sum_eq_single iLast] at hr
      · have hrev : H - (iLast.val + 1) = 0 := by dsimp [iLast]; omega
        simpa [hrev] using hr
      · intro i _ hne
        have hne' : i.val + 1 ≠ H := fun heq => hne (Fin.ext (by dsimp [iLast]; omega))
        simp [hzeros i hne']
      · intro hnot; exact absurd (Finset.mem_univ iLast) hnot

/-- Pure `IsFO` formula on `Fin (2 * k + 2) → Fin n` expressing `lexRank l = k * bitWidth n`. -/
noncomputable def isCSALFOM (k : ℕ) : FOMFormula emptyLanguage (Fin (2 * k + 2)) :=
  FOMFormula.exs (2 * k + 2) (FOMFormula.and
    ((isBitWidthTupleFOM (2 * k + 2) (by omega)).relabel Sum.inr)
    ((tupleMulConstFOM (2 * k + 2) k).relabel Sum.swap))

theorem isFO_isCSALFOM (k : ℕ) : FOMFormula.IsFO (isCSALFOM k) :=
  FOMFormula.isFO_exs _ _ ⟨FOMFormula.isFO_relabel _ _ (isFO_isBitWidthTupleFOM _ _),
    FOMFormula.isFO_relabel _ _ (isFO_tupleMulConstFOM _ _)⟩

theorem realize_isCSALFOM {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (l : Fin (2 * k + 2) → Fin n) :
    (isCSALFOM k).Realize l ↔ lexRank l = k * bitWidth n := by
  simp only [isCSALFOM, FOMFormula.realize_exs, FOMFormula.realize_and, FOMFormula.realize_relabel]
  have c1 : ∀ e : Fin (2 * k + 2) → Fin n,
      (Sum.elim l e ∘ (Sum.inr : Fin (2 * k + 2) → Fin (2 * k + 2) ⊕ Fin (2 * k + 2))) = e :=
    fun _ => by funext i; rfl
  have c2 : ∀ e : Fin (2 * k + 2) → Fin n, (Sum.elim l e ∘ Sum.swap) = Sum.elim e l :=
    fun _ => by funext z; cases z <;> rfl
  simp_rw [c1, c2, realize_isBitWidthTupleFOM hn (H := 2 * k + 2) (by omega),
    realize_tupleMulConstFOM hn (2 * k + 2)]
  constructor
  · rintro ⟨e, he, hl⟩; rw [hl, he]
  · intro hl
    have hblt : bitWidth n < n ^ (2 * k + 2) := by
      have h1 := bitWidth_lt hn
      have h2 : n < n ^ (2 * k + 2) := by
        calc n = n ^ 1 := (pow_one n).symm
          _ < n ^ (2 * k + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    let e : Fin (2 * k + 2) → Fin n := lexEquiv.symm ⟨bitWidth n, hblt⟩
    have he : lexRank e = bitWidth n := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    exact ⟨e, he, by rw [he, hl]⟩

/-- Pure `IsFO` formula on `Fin (2 * k + 2) → Fin n` expressing `lexRank w = k * bitWidth n + 1`. -/
noncomputable def isCSAWFOM (k : ℕ) : FOMFormula emptyLanguage (Fin (2 * k + 2)) :=
  FOMFormula.exs (2 * k + 2) (FOMFormula.and
    ((isCSALFOM k).relabel Sum.inr)
    ((tupleSuccFOM (2 * k + 2)).relabel Sum.swap))

theorem isFO_isCSAWFOM (k : ℕ) : FOMFormula.IsFO (isCSAWFOM k) :=
  FOMFormula.isFO_exs _ _ ⟨FOMFormula.isFO_relabel _ _ (isFO_isCSALFOM k),
    FOMFormula.isFO_relabel _ _ (isFO_tupleSuccFOM _)⟩

theorem realize_isCSAWFOM {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (w : Fin (2 * k + 2) → Fin n) :
    (isCSAWFOM k).Realize w ↔ lexRank w = k * bitWidth n + 1 := by
  simp only [isCSAWFOM, FOMFormula.realize_exs, FOMFormula.realize_and, FOMFormula.realize_relabel]
  have c1 : ∀ l : Fin (2 * k + 2) → Fin n,
      (Sum.elim w l ∘ (Sum.inr : Fin (2 * k + 2) → Fin (2 * k + 2) ⊕ Fin (2 * k + 2))) = l :=
    fun _ => by funext i; rfl
  have c2 : ∀ l : Fin (2 * k + 2) → Fin n, (Sum.elim w l ∘ Sum.swap) = Sum.elim l w :=
    fun _ => by funext z; cases z <;> rfl
  simp_rw [c1, c2, realize_isCSALFOM hn hk, realize_tupleSuccFOM]
  constructor
  · rintro ⟨l, hl, hw⟩; omega
  · intro hw
    have hlt : k * bitWidth n < n ^ (2 * k + 2) := lt_trans (Nat.lt_succ_self _) (csaW_lt hn hk)
    let l : Fin (2 * k + 2) → Fin n := lexEquiv.symm ⟨k * bitWidth n, hlt⟩
    have hl : lexRank l = k * bitWidth n := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    exact ⟨l, hl, by omega⟩

/-- Pure `IsFO` formula expressing `lexRank p = 2 ^ (k * bitWidth n)`. -/
noncomputable def isCSAPowLFOM (k : ℕ) : FOMFormula emptyLanguage (Fin (2 * k + 2)) :=
  FOMFormula.exs (2 * k + 2) (FOMFormula.and
    ((isCSALFOM k).relabel Sum.inr) (tuplePowTwoFOM (2 * k + 2)))

theorem isFO_isCSAPowLFOM (k : ℕ) : FOMFormula.IsFO (isCSAPowLFOM k) :=
  FOMFormula.isFO_exs _ _ ⟨FOMFormula.isFO_relabel _ _ (isFO_isCSALFOM k),
    isFO_tuplePowTwoFOM _⟩

theorem realize_isCSAPowLFOM {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (p : Fin (2 * k + 2) → Fin n) :
    (isCSAPowLFOM k).Realize p ↔ lexRank p = 2 ^ (k * bitWidth n) := by
  simp only [isCSAPowLFOM, FOMFormula.realize_exs, FOMFormula.realize_and,
    FOMFormula.realize_relabel]
  have c1 : ∀ l : Fin (2 * k + 2) → Fin n,
      (Sum.elim p l ∘ (Sum.inr : Fin (2 * k + 2) → Fin (2 * k + 2) ⊕ Fin (2 * k + 2))) = l :=
    fun _ => by funext i; rfl
  simp_rw [c1, realize_isCSALFOM hn hk, realize_tuplePowTwoFOM hn (H := 2 * k + 2) (by omega)]
  constructor
  · rintro ⟨l, hl, hp⟩; rw [hp, hl]
  · intro hp
    have hlt : k * bitWidth n < n ^ (2 * k + 2) := lt_trans (Nat.lt_succ_self _) (csaW_lt hn hk)
    let l : Fin (2 * k + 2) → Fin n := lexEquiv.symm ⟨k * bitWidth n, hlt⟩
    have hl : lexRank l = k * bitWidth n := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    exact ⟨l, hl, by rw [hl, hp]⟩

/-- Pure `IsFO` formula expressing `lexRank p = 2 ^ (k * bitWidth n + 1)`. -/
noncomputable def isCSAPowL1FOM (k : ℕ) : FOMFormula emptyLanguage (Fin (2 * k + 2)) :=
  FOMFormula.exs (2 * k + 2) (FOMFormula.and
    ((isCSAPowLFOM k).relabel Sum.inr) ((tupleDoubleAddFOM (2 * k + 2) false).relabel Sum.swap))

theorem isFO_isCSAPowL1FOM (k : ℕ) : FOMFormula.IsFO (isCSAPowL1FOM k) :=
  FOMFormula.isFO_exs _ _ ⟨FOMFormula.isFO_relabel _ _ (isFO_isCSAPowLFOM k),
    FOMFormula.isFO_relabel _ _ (isFO_tupleDoubleAddFOM _ false)⟩

theorem realize_isCSAPowL1FOM {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (p : Fin (2 * k + 2) → Fin n) :
    (isCSAPowL1FOM k).Realize p ↔ lexRank p = 2 ^ (k * bitWidth n + 1) := by
  simp only [isCSAPowL1FOM, FOMFormula.realize_exs, FOMFormula.realize_and,
    FOMFormula.realize_relabel]
  have c1 : ∀ q : Fin (2 * k + 2) → Fin n,
      (Sum.elim p q ∘ (Sum.inr : Fin (2 * k + 2) → Fin (2 * k + 2) ⊕ Fin (2 * k + 2))) = q :=
    fun _ => by funext i; rfl
  have c2 : ∀ q : Fin (2 * k + 2) → Fin n, (Sum.elim p q ∘ Sum.swap) = Sum.elim q p :=
    fun _ => by funext z; cases z <;> rfl
  simp_rw [c1, c2, realize_isCSAPowLFOM hn hk,
    realize_tupleDoubleAddFOM hn (H := 2 * k + 2) (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, pow_succ, mul_comm (2 ^ (k * bitWidth n)) 2]
  constructor
  · rintro ⟨q, hq, hp⟩; rw [hp, hq]
  · intro hp
    have hlt : 2 ^ (k * bitWidth n) < n ^ (2 * k + 2) := by
      have := two_pow_csaL_succ_lt hn hk; rw [pow_succ] at this; omega
    let q : Fin (2 * k + 2) → Fin n := lexEquiv.symm ⟨2 ^ (k * bitWidth n), hlt⟩
    have hq : lexRank q = 2 ^ (k * bitWidth n) := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    exact ⟨q, hq, by rw [hq, hp]⟩

/-- Pure `IsFO` formula expressing `1 ≤ lexRank h ∧ lexRank h < 2 ^ (k * bitWidth n)`. -/
noncomputable def csaInternalFOM (k : ℕ) : FOMFormula emptyLanguage (Fin (2 * k + 2)) :=
  FOMFormula.and (FOMFormula.not (tupleIsZeroFOM (2 * k + 2)))
    (FOMFormula.exs (2 * k + 2) (FOMFormula.and
      ((isCSAPowLFOM k).relabel Sum.inr) (FOMFormula.tupleLt Sum.inl Sum.inr)))

theorem isFO_csaInternalFOM (k : ℕ) : FOMFormula.IsFO (csaInternalFOM k) :=
  ⟨isFO_tupleIsZeroFOM _, FOMFormula.isFO_exs _ _
    ⟨FOMFormula.isFO_relabel _ _ (isFO_isCSAPowLFOM k), FOMFormula.isFO_tupleLt _ _⟩⟩

theorem realize_csaInternalFOM {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (h : Fin (2 * k + 2) → Fin n) :
    (csaInternalFOM k).Realize h ↔ 1 ≤ lexRank h ∧ lexRank h < 2 ^ (k * bitWidth n) := by
  simp only [csaInternalFOM, FOMFormula.realize_and, FOMFormula.realize_not,
    realize_tupleIsZeroFOM (by omega : 0 < n) (2 * k + 2), FOMFormula.realize_exs,
    FOMFormula.realize_relabel, FOMFormula.realize_tupleLt, Sum.elim_inl, Sum.elim_inr]
  have c1 : ∀ q : Fin (2 * k + 2) → Fin n,
      (Sum.elim h q ∘ (Sum.inr : Fin (2 * k + 2) → Fin (2 * k + 2) ⊕ Fin (2 * k + 2))) = q :=
    fun _ => by funext i; rfl
  simp_rw [c1, realize_isCSAPowLFOM hn hk]
  change (lexRank h ≠ 0 ∧ ∃ q : Fin (2 * k + 2) → Fin n,
    lexRank q = 2 ^ (k * bitWidth n) ∧ lexRank h < lexRank q) ↔ _
  constructor
  · rintro ⟨hne, q, hq, hlt⟩; omega
  · rintro ⟨h1, hlt⟩
    have hp : 2 ^ (k * bitWidth n) < n ^ (2 * k + 2) := by
      have := two_pow_csaL_succ_lt hn hk; rw [pow_succ] at this; omega
    let q : Fin (2 * k + 2) → Fin n := lexEquiv.symm ⟨2 ^ (k * bitWidth n), hp⟩
    have hq : lexRank q = 2 ^ (k * bitWidth n) := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    exact ⟨by omega, q, hq, by omega⟩

/-- Pure `IsFO` formula expressing `2 ^ L ≤ lexRank h < 2 ^ (L + 1)`. -/
noncomputable def csaLeafRangeFOM (k : ℕ) : FOMFormula emptyLanguage (Fin (2 * k + 2)) :=
  FOMFormula.and
    (FOMFormula.exs (2 * k + 2) (FOMFormula.and
      ((isCSAPowLFOM k).relabel Sum.inr) (FOMFormula.tupleLe Sum.inr Sum.inl)))
    (FOMFormula.exs (2 * k + 2) (FOMFormula.and
      ((isCSAPowL1FOM k).relabel Sum.inr) (FOMFormula.tupleLt Sum.inl Sum.inr)))

theorem isFO_csaLeafRangeFOM (k : ℕ) : FOMFormula.IsFO (csaLeafRangeFOM k) :=
  ⟨FOMFormula.isFO_exs _ _ ⟨FOMFormula.isFO_relabel _ _ (isFO_isCSAPowLFOM k),
    FOMFormula.isFO_tupleLe _ _⟩,
   FOMFormula.isFO_exs _ _ ⟨FOMFormula.isFO_relabel _ _ (isFO_isCSAPowL1FOM k),
    FOMFormula.isFO_tupleLt _ _⟩⟩

theorem realize_csaLeafRangeFOM {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (h : Fin (2 * k + 2) → Fin n) :
    (csaLeafRangeFOM k).Realize h ↔
      2 ^ (k * bitWidth n) ≤ lexRank h ∧ lexRank h < 2 ^ (k * bitWidth n + 1) := by
  simp only [csaLeafRangeFOM, FOMFormula.realize_and, FOMFormula.realize_exs,
    FOMFormula.realize_relabel, FOMFormula.realize_tupleLe, FOMFormula.realize_tupleLt,
    Sum.elim_inl, Sum.elim_inr]
  have c1 : ∀ q : Fin (2 * k + 2) → Fin n,
      (Sum.elim h q ∘ (Sum.inr : Fin (2 * k + 2) → Fin (2 * k + 2) ⊕ Fin (2 * k + 2))) = q :=
    fun _ => by funext i; rfl
  simp_rw [c1, realize_isCSAPowLFOM hn hk, realize_isCSAPowL1FOM hn hk]
  change ((∃ q : Fin (2 * k + 2) → Fin n, lexRank q = 2 ^ (k * bitWidth n) ∧
    lexRank q ≤ lexRank h) ∧
    (∃ q : Fin (2 * k + 2) → Fin n, lexRank q = 2 ^ (k * bitWidth n + 1) ∧
    lexRank h < lexRank q)) ↔ _
  constructor
  · rintro ⟨⟨q₁, hq₁, hle⟩, ⟨q₂, hq₂, hlt⟩⟩; omega
  · rintro ⟨hle, hlt⟩
    have hp1 := two_pow_csaL_succ_lt hn hk
    have hp0 : 2 ^ (k * bitWidth n) < n ^ (2 * k + 2) := by rw [pow_succ] at hp1; omega
    let q₁ : Fin (2 * k + 2) → Fin n := lexEquiv.symm ⟨2 ^ (k * bitWidth n), hp0⟩
    let q₂ : Fin (2 * k + 2) → Fin n := lexEquiv.symm ⟨2 ^ (k * bitWidth n + 1), hp1⟩
    have hq₁ : lexRank q₁ = 2 ^ (k * bitWidth n) := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    have hq₂ : lexRank q₂ = 2 ^ (k * bitWidth n + 1) := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    exact ⟨⟨q₁, hq₁, by omega⟩, ⟨q₂, hq₂, by omega⟩⟩

/-- Pure `IsFO` formula on `(idx, c) : (Fin H → Fin n) × Fin n` expressing
`c.val = sliceCoord n (lexRank idx) p` for fixed `p : ℕ` (`p < k`, `H = 2 * k + 2`, `n ≥ 2`). -/
private noncomputable def sliceMatchFOM (H p : ℕ) (hH : 1 ≤ H) :
    FOMFormula emptyLanguage (Fin H ⊕ Fin 1) :=
  -- `∃ bw, bw = bitWidth n ∧ ∃ base, base = p * bw ∧ ∀ b < bw.last,
  --   ∃ pos, pos = base + b ∧ (bit c b ↔ tupleBit idx pos)`
  FOMFormula.exs H (FOMFormula.exs H (FOMFormula.and
    ((isBitWidthTupleFOM H hH).relabel (fun i => .inl (.inr i)))
    (FOMFormula.and
      ((tupleMulConstFOM H p).relabel (Sum.elim (fun i => .inl (.inr i)) Sum.inr))
      (FOMFormula.all (FOMFormula.imp
        (FOMFormula.lt none (some (.inl (.inr ⟨H - 1, by omega⟩))))
        (FOMFormula.exs H (FOMFormula.exs H (FOMFormula.and
          (FOMFormula.and
            (FOMFormula.iAnd fun i : Fin H =>
              if i.val + 1 = H then FOMFormula.eq (.inl (.inr i)) (.inl (.inl none))
              else FOMFormula.isZero (.inl (.inr i)))
            ((tupleAddFOM H).relabel
              (Sum.elim (Sum.elim (fun i => .inl (.inl (some (.inr i)))) (fun i => .inl (.inr i)))
                Sum.inr)))
          (FOMFormula.iff
            (FOMFormula.bit (.inl (.inl (some (.inl (.inl (.inr 0)))))) (.inl (.inl none)))
            ((tupleBitRelFOM H).relabel
              (Sum.elim (fun i => .inl (.inl (some (.inl (.inl (.inl i)))))) Sum.inr)))))))))))

private theorem isFO_sliceMatchFOM (H p : ℕ) (hH : 1 ≤ H) :
    FOMFormula.IsFO (sliceMatchFOM H p hH) :=
  FOMFormula.isFO_exs _ _ (FOMFormula.isFO_exs _ _
    ⟨FOMFormula.isFO_relabel _ _ (isFO_isBitWidthTupleFOM H hH),
      ⟨FOMFormula.isFO_relabel _ _ (isFO_tupleMulConstFOM H p),
        ⟨FOMFormula.isFO_lt _ _,
          FOMFormula.isFO_exs _ _ (FOMFormula.isFO_exs _ _
            ⟨⟨FOMFormula.isFO_iAnd _ fun i => by split_ifs <;> simp,
              FOMFormula.isFO_relabel _ _ (isFO_tupleAddFOM H)⟩,
             ⟨⟨FOMFormula.isFO_bit _ _, FOMFormula.isFO_relabel _ _ (isFO_tupleBitRelFOM H)⟩,
              ⟨FOMFormula.isFO_relabel _ _ (isFO_tupleBitRelFOM H), FOMFormula.isFO_bit _ _⟩⟩⟩)⟩⟩⟩)

private theorem realize_sliceMatchFOM {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (p : Fin k)
    (idx : Fin (2 * k + 2) → Fin n) (c : Fin n) :
    (sliceMatchFOM (2 * k + 2) p.val (by omega)).Realize (Sum.elim idx fun _ => c) ↔
      c.val = sliceCoord n (lexRank idx) p.val := by
  let H := 2 * k + 2
  have hH1 : 1 ≤ H := by omega
  have hBlt : bitWidth n < n ^ H := by
    have h1 := bitWidth_lt hn
    have h2 : n < n ^ H := by
      calc n = n ^ 1 := (pow_one n).symm
        _ < n ^ H := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hpBlt : p.val * bitWidth n + bitWidth n < n ^ H := by
    have hp : p.val + 1 ≤ k := p.isLt
    have hmul : (p.val + 1) * bitWidth n ≤ k * bitWidth n := Nat.mul_le_mul_right _ hp
    rw [Nat.add_mul, one_mul] at hmul
    have hW := csaW_lt hn hk
    change p.val * bitWidth n + bitWidth n < n ^ (2 * k + 2)
    omega
  rw [eq_sliceCoord_iff_testBit hn (lexRank idx) p.val c]
  simp only [sliceMatchFOM, FOMFormula.realize_exs, FOMFormula.realize_and,
    FOMFormula.realize_relabel, FOMFormula.realize_all, FOMFormula.realize_imp,
    FOMFormula.realize_lt, FOMFormula.realize_iAnd, FOMFormula.realize_iff,
    FOMFormula.realize_bit, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some]
  have cBw : ∀ bw base : Fin (2 * k + 2) → Fin n,
      (Sum.elim (Sum.elim (Sum.elim idx fun _ : Fin 1 => c) bw) base ∘
        fun i : Fin (2 * k + 2) => .inl (.inr i)) = bw := fun _ _ => by funext i; rfl
  have cMul : ∀ bw base : Fin (2 * k + 2) → Fin n,
      (Sum.elim (Sum.elim (Sum.elim idx fun _ : Fin 1 => c) bw) base ∘
        Sum.elim (fun i : Fin (2 * k + 2) => .inl (.inr i)) Sum.inr) = Sum.elim bw base :=
    fun _ _ => by funext z; cases z <;> rfl
  have cAdd : ∀ (bw base : Fin (2 * k + 2) → Fin n) (b : Fin n)
      (bt pos : Fin (2 * k + 2) → Fin n),
      (Sum.elim (Sum.elim (Option.elim · b (Sum.elim (Sum.elim (Sum.elim idx fun _ : Fin 1 => c) bw)
        base)) bt) pos ∘
        Sum.elim (Sum.elim (fun i : Fin (2 * k + 2) => .inl (.inl (some (.inr i))))
          (fun i : Fin (2 * k + 2) => .inl (.inr i))) Sum.inr) = Sum.elim (Sum.elim base bt) pos :=
    fun _ _ _ _ _ => by funext z; rcases z with (z | z) | z <;> rfl
  have cBit : ∀ (bw base : Fin (2 * k + 2) → Fin n) (b : Fin n)
      (bt pos : Fin (2 * k + 2) → Fin n),
      (Sum.elim (Sum.elim (Option.elim · b (Sum.elim (Sum.elim (Sum.elim idx fun _ : Fin 1 => c) bw)
        base)) bt) pos ∘
        Sum.elim (fun i : Fin (2 * k + 2) => .inl (.inl (some (.inl (.inl (.inl i)))))) Sum.inr) =
        Sum.elim idx pos :=
    fun _ _ _ _ _ => by funext z; cases z <;> rfl
  simp_rw [cBw, cMul, realize_isBitWidthTupleFOM hn (H := 2 * k + 2) (by omega),
    realize_tupleMulConstFOM hn (2 * k + 2)]
  have hbt_rank : ∀ (bt : Fin H → Fin n) (b : Fin n),
      (∀ i : Fin H, (if i.val + 1 = H then bt i = b else (bt i).val = 0)) →
        lexRank bt = b.val := by
    intro bt b hbt
    let iLast : Fin H := ⟨H - 1, by omega⟩
    rw [Cslib.Logic.FO.Ordered.lexRank_apply, Finset.sum_eq_single iLast]
    · have h1 := hbt iLast
      have heq : iLast.val + 1 = H := by dsimp [iLast]; omega
      simp only [heq, ↓reduceIte] at h1
      have hrev : H - (iLast.val + 1) = 0 := by dsimp [iLast]; omega
      simp [h1, hrev]
    · intro i _ hne
      have hne' : i.val + 1 ≠ H := fun heq => hne (Fin.ext (by dsimp [iLast]; omega))
      have h1 := hbt i
      simp only [hne', ↓reduceIte] at h1
      simp [h1]
    · intro hnot; exact absurd (Finset.mem_univ iLast) hnot
  constructor
  · rintro ⟨bw, base, hbw, hbase, hall⟩ b hb
    have hblt : b < n := lt_trans hb (bitWidth_lt hn)
    have hbw_last : (bw ⟨2 * k + 2 - 1, by omega⟩).val = bitWidth n := by
      have h' := (realize_isBitWidthTupleFOM hn (H := 2 * k + 2) (by omega) bw).mpr hbw
      simp only [isBitWidthTupleFOM, FOMFormula.realize_and, FOMFormula.realize_relabel] at h'
      exact (realize_isBitWidthFOM hn _).mp h'.2
    obtain ⟨bt, pos, ⟨hbt, hadd⟩, hiff⟩ := hall ⟨b, hblt⟩ (by
      change b < (bw ⟨2 * k + 2 - 1, by omega⟩).val; omega)
    rw [cAdd, realize_tupleAddFOM hn] at hadd
    rw [cBit, realize_tupleBitRelFOM (by omega)] at hiff
    have hbt' : ∀ i : Fin H, if i.val + 1 = H then bt i = ⟨b, hblt⟩ else (bt i).val = 0 := by
      intro i
      have hi := hbt i
      by_cases h1 : i.val + 1 = 2 * k + 2
      · simp only [h1, ↓reduceIte, FOMFormula.realize_eq, Sum.elim_inl, Sum.elim_inr,
          Option.elim_none] at hi
        simp only [H, h1, ↓reduceIte]
        exact hi
      · simp only [h1, ↓reduceIte, FOMFormula.realize_isZero, Sum.elim_inl, Sum.elim_inr] at hi
        simp only [H, h1, ↓reduceIte]
        exact hi
    have hbt_r := hbt_rank bt ⟨b, hblt⟩ hbt'
    have hpos_r : lexRank pos = p.val * bitWidth n + b := by rw [← hadd, hbase, hbw, hbt_r]
    rw [hpos_r] at hiff
    exact Bool.eq_iff_iff.mpr (by simpa using hiff)
  · intro hall
    let bw : Fin H → Fin n := lexEquiv.symm ⟨bitWidth n, hBlt⟩
    have hbw : lexRank bw = bitWidth n := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    have hbw_last : (bw ⟨2 * k + 2 - 1, by omega⟩).val = bitWidth n := by
      have h' := (realize_isBitWidthTupleFOM hn (H := 2 * k + 2) (by omega) bw).mpr hbw
      simp only [isBitWidthTupleFOM, FOMFormula.realize_and, FOMFormula.realize_relabel] at h'
      exact (realize_isBitWidthFOM hn _).mp h'.2
    let base : Fin H → Fin n := lexEquiv.symm ⟨p.val * bitWidth n, by omega⟩
    have hbase : lexRank base = p.val * bitWidth n := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    refine ⟨bw, base, hbw, by rw [hbase, hbw], fun b hb => ?_⟩
    have hblt : b.val < bitWidth n := by
      change b.val < (bw ⟨2 * k + 2 - 1, by omega⟩).val at hb; omega
    let bt : Fin H → Fin n := fun i => if i.val + 1 = 2 * k + 2 then b else ⟨0, by omega⟩
    have hbt_r : lexRank bt = b.val := hbt_rank bt b (fun i => by
      by_cases hi : i.val + 1 = 2 * k + 2 <;> simp only [bt, H, hi, ↓reduceIte])
    let pos : Fin H → Fin n := lexEquiv.symm ⟨p.val * bitWidth n + b.val, by omega⟩
    have hpos_r : lexRank pos = p.val * bitWidth n + b.val := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    refine ⟨bt, pos, ⟨fun i => ?_, ?_⟩, ?_⟩
    · by_cases hi : i.val + 1 = 2 * k + 2
      · simp only [hi, ↓reduceIte, FOMFormula.realize_eq, Sum.elim_inl, Sum.elim_inr,
          Option.elim_none, bt]
      · simp only [hi, ↓reduceIte, FOMFormula.realize_isZero, Sum.elim_inl, Sum.elim_inr, bt]
    · rw [cAdd, realize_tupleAddFOM hn, hbase, hbt_r, hpos_r]
    · rw [cBit, realize_tupleBitRelFOM (by omega), hpos_r]
      simp [hall b.val hblt]

/-- Pure `IsFO` formula on `(h, xs) : (Fin (2 * k + 2) → Fin n) × (Fin k → Fin n)` expressing that
`h` is a valid CSA leaf (`2 ^ L ≤ lexRank h < 2 ^ (L + 1)`) decoding to `xs`. -/
noncomputable def csaValidLeafCoordFOM (k : ℕ) :
    FOMFormula emptyLanguage (Fin (2 * k + 2) ⊕ Fin k) :=
  let H := 2 * k + 2
  FOMFormula.and ((csaLeafRangeFOM k).relabel Sum.inl)
    (FOMFormula.exs H (FOMFormula.exs H (FOMFormula.and
      ((isCSALFOM k).relabel Sum.inr)
      (FOMFormula.and
        ((tupleClearBitFOM H).relabel
          (Sum.elim (Sum.elim (fun i => .inl (.inl (.inl i))) (fun i => .inl (.inr i))) Sum.inr))
        (FOMFormula.iAnd fun p : Fin k =>
          (sliceMatchFOM H p.val (by omega)).relabel
            (Sum.elim (fun i => .inl (.inr i)) (fun _ => .inl (.inl (.inr p)))))))))

theorem isFO_csaValidLeafCoordFOM (k : ℕ) : FOMFormula.IsFO (csaValidLeafCoordFOM k) :=
  ⟨FOMFormula.isFO_relabel _ _ (isFO_csaLeafRangeFOM k),
    FOMFormula.isFO_exs _ _ (FOMFormula.isFO_exs _ _
      ⟨FOMFormula.isFO_relabel _ _ (isFO_isCSALFOM k),
        ⟨FOMFormula.isFO_relabel _ _ (isFO_tupleClearBitFOM _),
          FOMFormula.isFO_iAnd _ fun p =>
            FOMFormula.isFO_relabel _ _ (isFO_sliceMatchFOM _ p.val (by omega))⟩⟩)⟩

theorem realize_csaValidLeafCoordFOM {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (h : Fin (2 * k + 2) → Fin n) (xs : Fin k → Fin n) :
    (csaValidLeafCoordFOM k).Realize (Sum.elim h xs) ↔
      (2 ^ (k * bitWidth n) ≤ lexRank h ∧ lexRank h < 2 ^ (k * bitWidth n + 1) ∧
        ∀ p : Fin k, (xs p).val = sliceCoord n (lexRank h - 2 ^ (k * bitWidth n)) p.val) := by
  let H := 2 * k + 2
  simp only [csaValidLeafCoordFOM, FOMFormula.realize_and, FOMFormula.realize_relabel,
    FOMFormula.realize_exs, FOMFormula.realize_iAnd]
  have c0 : (Sum.elim h xs ∘ (Sum.inl : Fin (2 * k + 2) → Fin (2 * k + 2) ⊕ Fin k)) = h := by
    funext i; rfl
  rw [c0, realize_csaLeafRangeFOM hn hk]
  have c1 : ∀ idx l : Fin (2 * k + 2) → Fin n,
      (Sum.elim (Sum.elim (Sum.elim h xs) idx) l ∘ Sum.inr) = l :=
    fun _ _ => by funext i; rfl
  have c2 : ∀ idx l : Fin (2 * k + 2) → Fin n,
      (Sum.elim (Sum.elim (Sum.elim h xs) idx) l ∘
        Sum.elim (Sum.elim (fun i : Fin (2 * k + 2) => .inl (.inl (.inl i)))
          (fun i : Fin (2 * k + 2) => .inl (.inr i))) Sum.inr) =
        Sum.elim (Sum.elim h idx) l :=
    fun _ _ => by funext z; rcases z with (z | z) | z <;> rfl
  have c3 : ∀ (idx l : Fin (2 * k + 2) → Fin n) (p : Fin k),
      (Sum.elim (Sum.elim (Sum.elim h xs) idx) l ∘
        Sum.elim (fun i : Fin (2 * k + 2) => .inl (.inr i))
          (fun _ : Fin 1 => .inl (.inl (.inr p)))) =
        Sum.elim idx (fun _ : Fin 1 => xs p) :=
    fun _ _ _ => by funext z; cases z <;> rfl
  simp_rw [c1, c2, c3, realize_isCSALFOM hn hk, realize_sliceMatchFOM hn hk]
  have hbit_of_range : 2 ^ (k * bitWidth n) ≤ lexRank h →
      lexRank h < 2 ^ (k * bitWidth n + 1) →
      (lexRank h).testBit (k * bitWidth n) = true := by
    intro hlo hhi
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    have hdiv : lexRank h / 2 ^ (k * bitWidth n) = 1 := by
      rw [pow_succ] at hhi
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hdiv]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, idx, l, hl, hclr, hsl⟩
    have hbit : (lexRank h).testBit (lexRank l) = true := by
      rw [hl]; exact hbit_of_range hlo hhi
    rw [realize_tupleClearBitFOM hn (by omega) h idx l hbit, hl] at hclr
    refine ⟨hlo, hhi, fun p => ?_⟩
    have := hsl p; rwa [hclr] at this
  · rintro ⟨hlo, hhi, hsl⟩
    refine ⟨⟨hlo, hhi⟩, ?_⟩
    have hLlt : k * bitWidth n < n ^ H := lt_trans (Nat.lt_succ_self _) (csaW_lt hn hk)
    have hidxlt : lexRank h - 2 ^ (k * bitWidth n) < n ^ H :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Cslib.Logic.FO.Ordered.lexRank_lt h)
    let l : Fin H → Fin n := lexEquiv.symm ⟨k * bitWidth n, hLlt⟩
    let idx : Fin H → Fin n := lexEquiv.symm ⟨lexRank h - 2 ^ (k * bitWidth n), hidxlt⟩
    have hl : lexRank l = k * bitWidth n := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    have hidx : lexRank idx = lexRank h - 2 ^ (k * bitWidth n) := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    have hbit : (lexRank h).testBit (lexRank l) = true := by
      rw [hl]; exact hbit_of_range hlo hhi
    refine ⟨idx, l, hl, ?_, fun p => by rw [hidx]; exact hsl p⟩
    rw [realize_tupleClearBitFOM hn (by omega) h idx l hbit, hl, hidx]

/-- Pure `IsFO` formula recognizing valid CSA leaf indices. -/
noncomputable def csaValidLeafFOM (k : ℕ) : FOMFormula emptyLanguage (Fin (2 * k + 2)) :=
  FOMFormula.exs k (csaValidLeafCoordFOM k)

theorem isFO_csaValidLeafFOM (k : ℕ) : FOMFormula.IsFO (csaValidLeafFOM k) :=
  FOMFormula.isFO_exs _ _ (isFO_csaValidLeafCoordFOM k)

theorem realize_csaValidLeafFOM {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (h : Fin (2 * k + 2) → Fin n) :
    (csaValidLeafFOM k).Realize h ↔
      2 ^ (k * bitWidth n) ≤ lexRank h ∧ lexRank h < 2 ^ (k * bitWidth n + 1) ∧
        validLeaf n k (lexRank h - 2 ^ (k * bitWidth n)) := by
  simp only [csaValidLeafFOM, FOMFormula.realize_exs, realize_csaValidLeafCoordFOM hn hk]
  constructor
  · rintro ⟨xs, hlo, hhi, hxs⟩
    exact ⟨hlo, hhi, fun p => by rw [← hxs p]; exact (xs p).isLt⟩
  · rintro ⟨hlo, hhi, hval⟩
    exact ⟨decodeLeaf n k (lexRank h - 2 ^ (k * bitWidth n)) hval, hlo, hhi, fun _ => rfl⟩

end Papers.arxiv_1704_08705
