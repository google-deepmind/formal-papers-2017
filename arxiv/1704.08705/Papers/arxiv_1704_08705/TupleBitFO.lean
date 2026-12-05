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

public import Papers.arxiv_1704_08705.UniformTC0

/-!
# Pure Ordered-FO Tuple Bit-Arithmetic Helpers

Provides pure `IsFO` formulas over `(Fin n, ≤, BIT)` manipulating `H`-tuples (`Fin H → Fin n`)
via their base-`n` `lexRank`: successor (`tupleSuccFOM`), zero (`tupleIsZeroFOM`), bit test
(`tupleBitRelFOM`), doubling (`tupleDoubleAddFOM`), halving (`tupleHalfFOM`), powers of two
(`tuplePowTwoFOM`), bit clearing (`tupleClearBitFOM`), base-`n` tuple addition (`tupleAddFOM`),
constant multiplication (`tupleMulConstFOM`), and majority thresholds (`isMajThresholdFOM`).
-/

public section

namespace Papers.arxiv_1704_08705

open Cslib.Logic.FO.Ordered (lexEquiv lexRank)

/-! ### Bit width `B(n) = ⌈log₂ n⌉` -/

/-- Bit width `B(n) = ⌈log₂ n⌉ = log₂(n - 1) + 1` for `n ≥ 2` (and `1` for `n ≤ 1`). -/
@[expose] def bitWidth (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else Nat.log 2 (n - 1) + 1

theorem bitWidth_eq (n : ℕ) : bitWidth n = if n ≤ 1 then 1 else Nat.log 2 (n - 1) + 1 := by rfl

theorem bitWidth_pos (n : ℕ) : 0 < bitWidth n := by
  unfold bitWidth; split_ifs <;> omega

theorem le_two_pow_bitWidth {n : ℕ} (hn : 2 ≤ n) : n ≤ 2 ^ bitWidth n := by
  have h1 : ¬ n ≤ 1 := by omega
  simp only [bitWidth, h1, ↓reduceIte]
  have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n - 1)
  omega

theorem two_pow_bitWidth_lt {n : ℕ} (hn : 2 ≤ n) : 2 ^ bitWidth n < 2 * n := by
  have h1 : ¬ n ≤ 1 := by omega
  simp only [bitWidth, h1, ↓reduceIte, pow_succ]
  have h2 : 2 ^ Nat.log 2 (n - 1) ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
  omega

theorem bitWidth_lt {n : ℕ} (hn : 2 ≤ n) : bitWidth n < n := by
  have h1 : ¬ n ≤ 1 := by omega
  simp only [bitWidth, h1, ↓reduceIte]
  have hpow : 2 ^ Nat.log 2 (n - 1) ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
  have hlt : Nat.log 2 (n - 1) < 2 ^ Nat.log 2 (n - 1) := Nat.lt_two_pow_self
  omega

theorem bitWidth_le_log_add_one (n : ℕ) : bitWidth n ≤ Nat.log 2 n + 1 := by
  unfold bitWidth
  split_ifs with h
  · omega
  · exact Nat.add_le_add_right (Nat.log_mono_right (Nat.sub_le n 1)) 1

/-- For `m ≥ 4`, `m ≤ 2 ^ (m - 1)` so all bits of `a, b, 2 * a` (`a, b < m`) lie below `m`. -/
theorem pow_le_two_pow_pred {m : ℕ} (hm : 4 ≤ m) : m ≤ 2 ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
      by_cases hk : k = 3
      · subst hk; decide
      · have hk4 : 4 ≤ k := by omega
        have h1 := ih hk4
        have h2 : k - 1 + 1 = k := by omega
        rw [Nat.succ_sub_one, ← h2, pow_succ]
        omega

/-- Pure `IsFO` formula expressing `x = bitWidth n` (for `n ≥ 2`). -/
noncomputable def isBitWidthFOM : FOMFormula emptyLanguage (Fin 1) :=
  FOMFormula.ex (FOMFormula.and (FOMFormula.isMax none)
    (FOMFormula.ex (FOMFormula.and (FOMFormula.highestBitFOM (some none) none)
      (FOMFormula.isSucc none (some (some 0))))))

theorem isFO_isBitWidthFOM : FOMFormula.IsFO isBitWidthFOM :=
  ⟨FOMFormula.isFO_isMax _, ⟨FOMFormula.isFO_highestBitFOM _ _, FOMFormula.isFO_isSucc _ _⟩⟩

theorem realize_isBitWidthFOM {n : ℕ} (hn : 2 ≤ n) (v : Fin 1 → Fin n) :
    isBitWidthFOM.Realize v ↔ (v 0).val = bitWidth n := by
  have hn0 : 0 < n := by omega
  have h1 : ¬ n ≤ 1 := by omega
  simp only [isBitWidthFOM, FOMFormula.realize_ex, FOMFormula.realize_and,
    FOMFormula.realize_isMax, FOMFormula.realize_highestBitFOM hn0,
    FOMFormula.realize_isSucc, Option.elim_none, Option.elim_some, bitWidth, h1, ↓reduceIte]
  constructor
  · rintro ⟨mx, hmx, h, ⟨hle, hlt⟩, hsucc⟩
    have hlog : h.val = Nat.log 2 (n - 1) := by
      have h' : 2 ^ h.val ≤ n - 1 ∧ n - 1 < 2 ^ (h.val + 1) := by omega
      exact ((Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr h').symm
    omega
  · intro hv
    refine ⟨⟨n - 1, by omega⟩, rfl, ⟨Nat.log 2 (n - 1), ?_⟩, ?_, ?_⟩
    · have := bitWidth_lt hn; simp only [bitWidth, h1, ↓reduceIte] at this; omega
    · exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) (n - 1)⟩
    · dsimp; omega

/-! ### Basic `H`-tuple predicates: zero, successor, bit test -/

/-- Pure `IsFO` formula expressing `lexRank y = lexRank x + 1` on `H`-tuples. -/
noncomputable def tupleSuccFOM (H : ℕ) : FOMFormula emptyLanguage (Fin H ⊕ Fin H) :=
  FOMFormula.and
    (FOMFormula.tupleLt Sum.inl Sum.inr)
    (FOMFormula.alls H (FOMFormula.imp
      (FOMFormula.tupleLt (fun i => .inl (.inl i)) Sum.inr)
      (FOMFormula.tupleLe (fun i => .inl (.inr i)) Sum.inr)))

theorem isFO_tupleSuccFOM (H : ℕ) : FOMFormula.IsFO (tupleSuccFOM H) :=
  ⟨FOMFormula.isFO_tupleLt _ _, FOMFormula.isFO_alls _ _
    ⟨FOMFormula.isFO_tupleLt _ _, FOMFormula.isFO_tupleLe _ _⟩⟩

theorem realize_tupleSuccFOM {n : ℕ} (H : ℕ) (x y : Fin H → Fin n) :
    (tupleSuccFOM H).Realize (Sum.elim x y) ↔ lexRank y = lexRank x + 1 := by
  simp only [tupleSuccFOM, FOMFormula.realize_and, FOMFormula.realize_tupleLt,
    FOMFormula.realize_alls, FOMFormula.realize_imp, FOMFormula.realize_tupleLe,
    Sum.elim_inl, Sum.elim_inr]
  change (lexRank x < lexRank y ∧ ∀ z : Fin H → Fin n, lexRank x < lexRank z →
    lexRank y ≤ lexRank z) ↔ _
  constructor
  · rintro ⟨hlt, hmin⟩
    by_contra hne
    have hlt2 : lexRank x + 1 < lexRank y := by omega
    have hbd : lexRank x + 1 < n ^ H := lt_trans hlt2 (Cslib.Logic.FO.Ordered.lexRank_lt y)
    let z : Fin H → Fin n := lexEquiv.symm ⟨lexRank x + 1, hbd⟩
    have hz : lexRank z = lexRank x + 1 := by
      change (lexEquiv (lexEquiv.symm _)).val = _
      rw [lexEquiv.apply_symm_apply]
    have := hmin z (by omega)
    omega
  · intro heq
    exact ⟨by omega, fun z hz => by omega⟩

/-- Pure `IsFO` formula expressing `lexRank x = 0` on `H`-tuples. -/
noncomputable def tupleIsZeroFOM (H : ℕ) : FOMFormula emptyLanguage (Fin H) :=
  FOMFormula.iAnd fun i : Fin H => FOMFormula.isZero i

theorem isFO_tupleIsZeroFOM (H : ℕ) : FOMFormula.IsFO (tupleIsZeroFOM H) :=
  FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_isZero _

theorem realize_tupleIsZeroFOM {n : ℕ} (hn : 0 < n) (H : ℕ) (x : Fin H → Fin n) :
    (tupleIsZeroFOM H).Realize x ↔ lexRank x = 0 := by
  simp only [tupleIsZeroFOM, FOMFormula.realize_iAnd, FOMFormula.realize_isZero,
    Cslib.Logic.FO.Ordered.lexRank_apply]
  constructor
  · intro h
    exact Finset.sum_eq_zero fun i _ => by simp [h i]
  · intro h i
    have h0 := (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
    rcases Nat.mul_eq_zero.mp h0 with hxi | hpow
    · exact hxi
    · exact absurd hpow (Nat.ne_of_gt (Nat.pow_pos hn))

/-- Pure `IsFO` formula checking `(lexRank x).testBit (lexRank j) = true` on `H`-tuples. -/
noncomputable def tupleBitRelFOM (H : ℕ) : FOMFormula emptyLanguage (Fin H ⊕ Fin H) :=
  (FOMFormula.tupleBitFOM (L := emptyLanguage) H).relabel
    (fun p : Fin 2 × Fin H => if p.1 = 0 then .inl p.2 else .inr p.2)

theorem isFO_tupleBitRelFOM (H : ℕ) : FOMFormula.IsFO (tupleBitRelFOM H) :=
  FOMFormula.isFO_relabel _ _ (FOMFormula.isFO_tupleBitFOM H)

theorem realize_tupleBitRelFOM {n : ℕ} (hn : 0 < n) (H : ℕ) (x j : Fin H → Fin n) :
    (tupleBitRelFOM H).Realize (Sum.elim x j) ↔ (lexRank x).testBit (lexRank j) = true := by
  simp only [tupleBitRelFOM, FOMFormula.realize_relabel, FOMFormula.realize_tupleBitFOM hn]
  have h0 : (fun i : Fin H =>
      (Sum.elim x j ∘ fun p : Fin 2 × Fin H => if p.1 = 0 then .inl p.2 else .inr p.2) (0, i)) =
      x := by funext i; rfl
  have h1 : (fun i : Fin H =>
      (Sum.elim x j ∘ fun p : Fin 2 × Fin H => if p.1 = 0 then .inl p.2 else .inr p.2) (1, i)) =
      j := by funext i; rfl
  rw [h0, h1]

/-- Pure `IsFO` formula checking `(lexRank x).testBit 0 = true` on `H`-tuples. -/
noncomputable def tupleBitZeroFOM (H : ℕ) : FOMFormula emptyLanguage (Fin H) :=
  FOMFormula.exs H (FOMFormula.and ((tupleIsZeroFOM H).relabel Sum.inr) (tupleBitRelFOM H))

theorem isFO_tupleBitZeroFOM (H : ℕ) : FOMFormula.IsFO (tupleBitZeroFOM H) :=
  FOMFormula.isFO_exs _ _ ⟨FOMFormula.isFO_relabel _ _ (isFO_tupleIsZeroFOM H),
    isFO_tupleBitRelFOM H⟩

theorem realize_tupleBitZeroFOM {n : ℕ} (hn : 0 < n) (H : ℕ) (x : Fin H → Fin n) :
    (tupleBitZeroFOM H).Realize x ↔ (lexRank x).testBit 0 = true := by
  simp only [tupleBitZeroFOM, FOMFormula.realize_exs, FOMFormula.realize_and,
    FOMFormula.realize_relabel, realize_tupleBitRelFOM hn]
  have hz : ∀ j : Fin H → Fin n,
      (tupleIsZeroFOM H).Realize (Sum.elim x j ∘ (Sum.inr : Fin H → Fin H ⊕ Fin H)) ↔
        lexRank j = 0 := fun j => realize_tupleIsZeroFOM hn H j
  simp_rw [hz]
  constructor
  · rintro ⟨j, hj, hb⟩; rwa [hj] at hb
  · intro hb
    refine ⟨fun _ => ⟨0, hn⟩, ?_, ?_⟩
    · exact (realize_tupleIsZeroFOM hn H _).mp (by simp [tupleIsZeroFOM])
    · have h0 : lexRank (fun _ : Fin H => (⟨0, hn⟩ : Fin n)) = 0 :=
        (realize_tupleIsZeroFOM hn H _).mp (by simp [tupleIsZeroFOM])
      rwa [h0]

/-! ### Doubling, halving, powers of two, and bit clearing on `H`-tuples -/

private theorem eq_two_mul_add_iff_testBit {m a b : ℕ} (hm : 4 ≤ m) (ha : a < m) (hb : b < m)
    (odd : Bool) :
    b = 2 * a + (if odd then 1 else 0) ↔
      (b.testBit 0 = odd ∧ ∀ j < m - 1, b.testBit (j + 1) = a.testBit j) := by
  have hm_pow : m ≤ 2 ^ (m - 1) := pow_le_two_pow_pred hm
  have h2a : ∀ i : ℕ, (2 * a + (if odd then 1 else 0)).testBit i =
      match i with | 0 => odd | j + 1 => a.testBit j := by
    intro i
    cases odd with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        cases i with
        | zero => simp [Nat.testBit_zero]
        | succ j => rw [Nat.testBit_succ, Nat.mul_div_right _ (by decide : 0 < 2)]
    | true =>
        simp only [↓reduceIte]
        cases i with
        | zero => simp [Nat.testBit_zero]
        | succ j =>
            rw [Nat.testBit_succ]
            have : (2 * a + 1) / 2 = a := by omega
            rw [this]
  constructor
  · rintro rfl
    exact ⟨by rw [h2a 0], fun j _ => by rw [h2a (j + 1)]⟩
  · rintro ⟨h0, hshift⟩
    apply Nat.eq_of_testBit_eq
    intro i
    rw [h2a i]
    cases i with
    | zero => exact h0
    | succ j =>
        by_cases hj : j < m - 1
        · exact hshift j hj
        · have hjge : m - 1 ≤ j := Nat.le_of_not_lt hj
          have hpow1 : 2 ^ (m - 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hjge
          have hpow2 : 2 ^ (m - 1) ≤ 2 ^ (j + 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          dsimp only
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (hm_pow.trans hpow2)),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (hm_pow.trans hpow1))]

/-- Pure `IsFO` formula expressing `lexRank y = 2 * lexRank x + (if odd then 1 else 0)` on
`H`-tuples (valid whenever `n ≥ 2` and `H ≥ 2`). -/
noncomputable def tupleDoubleAddFOM (H : ℕ) (odd : Bool) :
    FOMFormula emptyLanguage (Fin H ⊕ Fin H) :=
  let bit0 : FOMFormula emptyLanguage (Fin H ⊕ Fin H) :=
    if odd then (tupleBitZeroFOM H).relabel Sum.inr
    else FOMFormula.not ((tupleBitZeroFOM H).relabel Sum.inr)
  let shiftCond : FOMFormula emptyLanguage (Fin H ⊕ Fin H) :=
    FOMFormula.alls H (FOMFormula.alls H (FOMFormula.imp
      ((tupleSuccFOM H).relabel (Sum.elim (fun i => .inl (.inr i)) Sum.inr))
      (FOMFormula.iff
        ((tupleBitRelFOM H).relabel (Sum.elim (fun i => .inl (.inl (.inr i))) Sum.inr))
        ((tupleBitRelFOM H).relabel
          (Sum.elim (fun i => .inl (.inl (.inl i))) (fun i => .inl (.inr i)))))))
  FOMFormula.and bit0 shiftCond

theorem isFO_tupleDoubleAddFOM (H : ℕ) (odd : Bool) :
    FOMFormula.IsFO (tupleDoubleAddFOM H odd) := by
  refine ⟨?_, FOMFormula.isFO_alls _ _ (FOMFormula.isFO_alls _ _
    ⟨FOMFormula.isFO_relabel _ _ (isFO_tupleSuccFOM H),
      ⟨⟨FOMFormula.isFO_relabel _ _ (isFO_tupleBitRelFOM H),
        FOMFormula.isFO_relabel _ _ (isFO_tupleBitRelFOM H)⟩,
       ⟨FOMFormula.isFO_relabel _ _ (isFO_tupleBitRelFOM H),
        FOMFormula.isFO_relabel _ _ (isFO_tupleBitRelFOM H)⟩⟩⟩)⟩
  cases odd <;> exact FOMFormula.isFO_relabel _ _ (isFO_tupleBitZeroFOM H)

private theorem four_le_pow_of_ge_two {n H : ℕ} (hn : 2 ≤ n) (hH : 2 ≤ H) : 4 ≤ n ^ H := by
  calc 4 = 2 ^ 2 := by decide
    _ ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
    _ ≤ n ^ H := Nat.pow_le_pow_right (by omega) hH

theorem realize_tupleDoubleAddFOM {n H : ℕ} (hn : 2 ≤ n) (hH : 2 ≤ H) (odd : Bool)
    (x y : Fin H → Fin n) :
    (tupleDoubleAddFOM H odd).Realize (Sum.elim x y) ↔
      lexRank y = 2 * lexRank x + (if odd then 1 else 0) := by
  have hn0 : 0 < n := by omega
  have hm4 : 4 ≤ n ^ H := four_le_pow_of_ge_two hn hH
  rw [eq_two_mul_add_iff_testBit hm4 (Cslib.Logic.FO.Ordered.lexRank_lt x)
    (Cslib.Logic.FO.Ordered.lexRank_lt y) odd]
  unfold tupleDoubleAddFOM
  simp only [FOMFormula.realize_and, FOMFormula.realize_alls, FOMFormula.realize_imp,
    FOMFormula.realize_iff, FOMFormula.realize_relabel]
  have hb0 : FOMFormula.Realize
      (if odd then (tupleBitZeroFOM H).relabel (Sum.inr : Fin H → Fin H ⊕ Fin H)
       else FOMFormula.not ((tupleBitZeroFOM H).relabel Sum.inr)) (Sum.elim x y) ↔
      (lexRank y).testBit 0 = odd := by
    cases odd with
    | true =>
        simp only [↓reduceIte, FOMFormula.realize_relabel]
        exact realize_tupleBitZeroFOM hn0 H y
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, FOMFormula.realize_not,
          FOMFormula.realize_relabel]
        have hy : (Sum.elim x y ∘ (Sum.inr : Fin H → Fin H ⊕ Fin H)) = y := by funext i; rfl
        rw [hy, realize_tupleBitZeroFOM hn0 H y]
        cases (lexRank y).testBit 0 <;> simp
  refine and_congr hb0 ?_
  have hstep : ∀ j j' : Fin H → Fin n,
      (Sum.elim (Sum.elim (Sum.elim x y) j) j' ∘
        Sum.elim (fun i => .inl (.inr i)) Sum.inr) = Sum.elim j j' ∧
      (Sum.elim (Sum.elim (Sum.elim x y) j) j' ∘
        Sum.elim (fun i => .inl (.inl (.inr i))) Sum.inr) = Sum.elim y j' ∧
      (Sum.elim (Sum.elim (Sum.elim x y) j) j' ∘
        Sum.elim (fun i => .inl (.inl (.inl i))) (fun i => .inl (.inr i))) = Sum.elim x j := by
    intro j j'; refine ⟨?_, ?_, ?_⟩ <;> (funext z; cases z <;> rfl)
  constructor
  · intro h j hj
    let jt : Fin H → Fin n := lexEquiv.symm ⟨j, by omega⟩
    let j't : Fin H → Fin n := lexEquiv.symm ⟨j + 1, by omega⟩
    have hjt : lexRank jt = j := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    have hj't : lexRank j't = j + 1 := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    have h1 := h jt j't
    obtain ⟨c1, c2, c3⟩ := hstep jt j't
    rw [c1, c2, c3, realize_tupleSuccFOM, realize_tupleBitRelFOM hn0,
      realize_tupleBitRelFOM hn0, hjt, hj't] at h1
    exact Bool.eq_iff_iff.mpr (h1 rfl)
  · intro h j j' hsucc
    obtain ⟨c1, c2, c3⟩ := hstep j j'
    rw [c1, realize_tupleSuccFOM] at hsucc
    rw [c2, c3, realize_tupleBitRelFOM hn0, realize_tupleBitRelFOM hn0, hsucc]
    have hjlt : lexRank j < n ^ H - 1 := by
      have := Cslib.Logic.FO.Ordered.lexRank_lt j'; omega
    rw [h (lexRank j) hjlt]

/-- Pure `IsFO` formula expressing `lexRank y = lexRank x / 2` on `H`-tuples (`n ≥ 2, H ≥ 2`). -/
noncomputable def tupleHalfFOM (H : ℕ) : FOMFormula emptyLanguage (Fin H ⊕ Fin H) :=
  FOMFormula.or
    ((tupleDoubleAddFOM H false).relabel Sum.swap)
    ((tupleDoubleAddFOM H true).relabel Sum.swap)

theorem isFO_tupleHalfFOM (H : ℕ) : FOMFormula.IsFO (tupleHalfFOM H) :=
  ⟨FOMFormula.isFO_relabel _ _ (isFO_tupleDoubleAddFOM H false),
    FOMFormula.isFO_relabel _ _ (isFO_tupleDoubleAddFOM H true)⟩

theorem realize_tupleHalfFOM {n H : ℕ} (hn : 2 ≤ n) (hH : 2 ≤ H) (x y : Fin H → Fin n) :
    (tupleHalfFOM H).Realize (Sum.elim x y) ↔ lexRank y = lexRank x / 2 := by
  have hswap : (Sum.elim x y ∘ Sum.swap) = Sum.elim y x := by funext z; cases z <;> rfl
  simp only [tupleHalfFOM, FOMFormula.realize_or, FOMFormula.realize_relabel, hswap,
    realize_tupleDoubleAddFOM hn hH, Bool.false_eq_true, ↓reduceIte, add_zero]
  omega

/-- Pure `IsFO` formula expressing `lexRank y = 2 ^ (lexRank e)` on `H`-tuples (`n ≥ 2, H ≥ 2`). -/
noncomputable def tuplePowTwoFOM (H : ℕ) : FOMFormula emptyLanguage (Fin H ⊕ Fin H) :=
  FOMFormula.and
    (tupleBitRelFOM H)
    (FOMFormula.alls H (FOMFormula.imp
      ((tupleBitRelFOM H).relabel (Sum.elim (fun i => .inl (.inl i)) Sum.inr))
      (FOMFormula.iAnd fun i : Fin H => FOMFormula.eq (.inr i) (.inl (.inr i)))))

theorem isFO_tuplePowTwoFOM (H : ℕ) : FOMFormula.IsFO (tuplePowTwoFOM H) :=
  ⟨isFO_tupleBitRelFOM H, FOMFormula.isFO_alls _ _
    ⟨FOMFormula.isFO_relabel _ _ (isFO_tupleBitRelFOM H),
      FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _⟩⟩

theorem realize_tuplePowTwoFOM {n H : ℕ} (hn : 2 ≤ n) (hH : 2 ≤ H)
    (y e : Fin H → Fin n) :
    (tuplePowTwoFOM H).Realize (Sum.elim y e) ↔ lexRank y = 2 ^ lexRank e := by
  have hn0 : 0 < n := by omega
  have hm4 : 4 ≤ n ^ H := four_le_pow_of_ge_two hn hH
  have hm_pow : n ^ H ≤ 2 ^ (n ^ H - 1) := pow_le_two_pow_pred hm4
  simp only [tuplePowTwoFOM, FOMFormula.realize_and, realize_tupleBitRelFOM hn0,
    FOMFormula.realize_alls, FOMFormula.realize_imp, FOMFormula.realize_relabel,
    FOMFormula.realize_iAnd, FOMFormula.realize_eq, Sum.elim_inl, Sum.elim_inr]
  have hcomp : ∀ j : Fin H → Fin n,
      (Sum.elim (Sum.elim y e) j ∘ Sum.elim (fun i => .inl (.inl i)) Sum.inr) = Sum.elim y j :=
    fun j => by funext z; cases z <;> rfl
  simp_rw [hcomp, realize_tupleBitRelFOM hn0]
  constructor
  · rintro ⟨he, honly⟩
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow]
    by_cases hi : lexRank e = i
    · subst hi; simpa using he
    · simp only [hi, decide_false]
      by_cases hilt : i < n ^ H
      · let jt : Fin H → Fin n := lexEquiv.symm ⟨i, hilt⟩
        have hjt : lexRank jt = i := by
          change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
        cases hbi : (lexRank y).testBit i with
        | false => rfl
        | true =>
            have hj_eq : jt = e := funext (honly jt (by rwa [hjt]))
            exact absurd (by rw [← hjt, hj_eq]) (Ne.symm hi)
      · have hle : 2 ^ (n ^ H - 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (Cslib.Logic.FO.Ordered.lexRank_lt y)
          (hm_pow.trans hle))
  · intro hy
    refine ⟨by rw [hy, Nat.testBit_two_pow]; simp, fun j hj => ?_⟩
    rw [hy, Nat.testBit_two_pow, decide_eq_true_eq] at hj
    exact fun i => congrFun (lexEquiv.injective (Fin.ext hj.symm)) i

/-- Pure `IsFO` formula expressing that `y` equals `x` with bit `e` cleared
(`lexRank y = lexRank x - 2 ^ lexRank e` when `(lexRank x).testBit (lexRank e) = true`). -/
noncomputable def tupleClearBitFOM (H : ℕ) :
    FOMFormula emptyLanguage ((Fin H ⊕ Fin H) ⊕ Fin H) :=
  FOMFormula.and
    (FOMFormula.not ((tupleBitRelFOM H).relabel
      (Sum.elim (fun i => .inl (.inr i)) Sum.inr)))
    (FOMFormula.alls H (FOMFormula.imp
      (FOMFormula.not (FOMFormula.iAnd fun i : Fin H => FOMFormula.eq (.inr i) (.inl (.inr i))))
      (FOMFormula.iff
        ((tupleBitRelFOM H).relabel (Sum.elim (fun i => .inl (.inl (.inr i))) Sum.inr))
        ((tupleBitRelFOM H).relabel (Sum.elim (fun i => .inl (.inl (.inl i))) Sum.inr)))))

theorem isFO_tupleClearBitFOM (H : ℕ) : FOMFormula.IsFO (tupleClearBitFOM H) :=
  ⟨FOMFormula.isFO_relabel _ _ (isFO_tupleBitRelFOM H),
    FOMFormula.isFO_alls _ _
      ⟨FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _,
        ⟨⟨FOMFormula.isFO_relabel _ _ (isFO_tupleBitRelFOM H),
          FOMFormula.isFO_relabel _ _ (isFO_tupleBitRelFOM H)⟩,
         ⟨FOMFormula.isFO_relabel _ _ (isFO_tupleBitRelFOM H),
          FOMFormula.isFO_relabel _ _ (isFO_tupleBitRelFOM H)⟩⟩⟩⟩

private theorem testBit_sub_two_pow {a e : ℕ} (hbit : a.testBit e = true) (i : ℕ) :
    (a - 2 ^ e).testBit i = if i = e then false else a.testBit i := by
  have hge : 2 ^ e ≤ a := Nat.ge_two_pow_of_testBit hbit
  rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hodd : (a / 2 ^ e) % 2 = 1 := decide_eq_true_eq.mp hbit
  rcases lt_trichotomy i e with hlt | rfl | hgt
  · have hne : i ≠ e := Nat.ne_of_lt hlt
    simp only [hne, ↓reduceIte]
    have hpow : 2 ^ e = 2 ^ (e - i) * 2 ^ i := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
    have hdiv : (a - 2 ^ e) / 2 ^ i + 2 ^ (e - i) = a / 2 ^ i := by
      have hp : 0 < 2 ^ i := Nat.pow_pos (by decide)
      have h1 : (a - 2 ^ e) + 2 ^ (e - i) * 2 ^ i = a := by
        rw [← hpow]; exact Nat.sub_add_cancel hge
      have h2 := Nat.add_mul_div_right (a - 2 ^ e) (2 ^ (e - i)) hp
      rw [h1] at h2
      exact h2.symm
    have heven : 2 ∣ 2 ^ (e - i) := by
      have h1 : e - i = (e - i - 1) + 1 := by omega
      rw [h1, pow_succ]; exact dvd_mul_left 2 _
    obtain ⟨t, ht⟩ := heven
    have hmod : (a - 2 ^ e) / 2 ^ i % 2 = a / 2 ^ i % 2 := by omega
    rw [hmod]
  · simp only [↓reduceIte, decide_eq_false_iff_not]
    have hp : 0 < 2 ^ i := Nat.pow_pos (by decide)
    have h1 : (a - 2 ^ i) + 1 * 2 ^ i = a := by omega
    have h2 := Nat.add_mul_div_right (a - 2 ^ i) 1 hp
    rw [h1] at h2
    omega
  · have hne : i ≠ e := Nat.ne_of_gt hgt
    simp only [hne, ↓reduceIte]
    have hpow : 2 ^ i = 2 ^ (i - e) * 2 ^ e := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hgt)]
    have hrem : 2 ^ e ≤ a % 2 ^ i := by
      have hdiv_mod : (a % 2 ^ i) / 2 ^ e = (a / 2 ^ e) % 2 ^ (i - e) := by
        have hp : 0 < 2 ^ e := Nat.pow_pos (by decide)
        have hq : a = (a / 2 ^ i) * (2 ^ (i - e) * 2 ^ e) + a % 2 ^ i := by
          rw [← hpow]; exact (Nat.div_add_mod' a (2 ^ i)).symm
        have h3 : a / 2 ^ e = (a / 2 ^ i) * 2 ^ (i - e) + (a % 2 ^ i) / 2 ^ e := by
          have := Nat.add_mul_div_right (a % 2 ^ i) ((a / 2 ^ i) * 2 ^ (i - e)) hp
          rw [show a % 2 ^ i + a / 2 ^ i * 2 ^ (i - e) * 2 ^ e = a by linarith] at this
          omega
        have hlt2 : (a % 2 ^ i) / 2 ^ e < 2 ^ (i - e) := by
          rw [Nat.div_lt_iff_lt_mul hp, ← hpow]
          exact Nat.mod_lt a (Nat.pow_pos (by decide))
        rw [h3, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt2]
      have hpos : 0 < (a % 2 ^ i) / 2 ^ e := by
        rw [hdiv_mod]
        have h2d : 2 ∣ 2 ^ (i - e) := by
          have h1 : i - e = (i - e - 1) + 1 := by omega
          rw [h1, pow_succ]; exact dvd_mul_left 2 _
        obtain ⟨t, ht⟩ := h2d
        have hpar : (a / 2 ^ e % 2 ^ (i - e)) % 2 = 1 := by
          rw [ht, Nat.mod_mul_right_mod]; exact hodd
        omega
      exact Nat.le_of_lt_succ (by
        have := Nat.div_pos_iff.mp hpos; omega)
    have hdiv_eq : (a - 2 ^ e) / 2 ^ i = a / 2 ^ i := by
      have hp : 0 < 2 ^ i := Nat.pow_pos (by decide)
      have hlt_r : a % 2 ^ i - 2 ^ e < 2 ^ i :=
        lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt a hp)
      have hdecomp : a - 2 ^ e = (a % 2 ^ i - 2 ^ e) + (a / 2 ^ i) * 2 ^ i := by
        have := Nat.div_add_mod' a (2 ^ i)
        omega
      rw [hdecomp, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hlt_r, zero_add]
    rw [hdiv_eq]

theorem realize_tupleClearBitFOM {n H : ℕ} (hn : 2 ≤ n) (hH : 2 ≤ H)
    (x y e : Fin H → Fin n) (hbit : (lexRank x).testBit (lexRank e) = true) :
    (tupleClearBitFOM H).Realize (Sum.elim (Sum.elim x y) e) ↔
      lexRank y = lexRank x - 2 ^ lexRank e := by
  have hn0 : 0 < n := by omega
  have hm4 : 4 ≤ n ^ H := four_le_pow_of_ge_two hn hH
  have hm_pow : n ^ H ≤ 2 ^ (n ^ H - 1) := pow_le_two_pow_pred hm4
  have hsub_bit := testBit_sub_two_pow hbit
  simp only [tupleClearBitFOM, FOMFormula.realize_and, FOMFormula.realize_not,
    FOMFormula.realize_alls, FOMFormula.realize_imp, FOMFormula.realize_iff,
    FOMFormula.realize_relabel, FOMFormula.realize_iAnd, FOMFormula.realize_eq,
    Sum.elim_inl, Sum.elim_inr]
  have c0 : (Sum.elim (Sum.elim x y) e ∘ Sum.elim (fun i => .inl (.inr i)) Sum.inr) =
      Sum.elim y e := by funext z; cases z <;> rfl
  have c1 : ∀ j : Fin H → Fin n,
      (Sum.elim (Sum.elim (Sum.elim x y) e) j ∘
        Sum.elim (fun i => .inl (.inl (.inr i))) Sum.inr) = Sum.elim y j :=
    fun j => by funext z; cases z <;> rfl
  have c2 : ∀ j : Fin H → Fin n,
      (Sum.elim (Sum.elim (Sum.elim x y) e) j ∘
        Sum.elim (fun i => .inl (.inl (.inl i))) Sum.inr) = Sum.elim x j :=
    fun j => by funext z; cases z <;> rfl
  rw [c0, realize_tupleBitRelFOM hn0]
  simp_rw [c1, c2, realize_tupleBitRelFOM hn0]
  constructor
  · rintro ⟨hy0, hrest⟩
    apply Nat.eq_of_testBit_eq
    intro i
    rw [hsub_bit i]
    by_cases hi : i = lexRank e
    · subst hi; simp only [↓reduceIte]; cases h : (lexRank y).testBit (lexRank e) <;> simp_all
    · simp only [hi, ↓reduceIte]
      by_cases hilt : i < n ^ H
      · let jt : Fin H → Fin n := lexEquiv.symm ⟨i, hilt⟩
        have hjt : lexRank jt = i := by
          change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
        have hne : ¬ ∀ a : Fin H, jt a = e a := fun hall => hi (by rw [← hjt, funext hall])
        exact Bool.eq_iff_iff.mpr (by simpa only [hjt] using hrest jt hne)
      · have hle : 2 ^ (n ^ H - 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Cslib.Logic.FO.Ordered.lexRank_lt y)
          (hm_pow.trans hle)),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (Cslib.Logic.FO.Ordered.lexRank_lt x)
            (hm_pow.trans hle))]
  · intro hy
    refine ⟨by rw [hy, hsub_bit]; simp, fun j hj => ?_⟩
    have hne : lexRank j ≠ lexRank e := fun heq => hj (fun a =>
      congrFun (lexEquiv.injective (Fin.ext heq)) a)
    simp [hy, hsub_bit, hne]

/-! ### Base-`n` tuple addition, constant multiplication, and majority thresholds -/

/-- Pure `IsFO` formula on 3 digits `(a, b, s) : Fin 3 → Fin n` expressing
`a.val + b.val + (if cin then 1 else 0) = s.val + (if cout then n else 0)` (for `n ≥ 2`). -/
noncomputable def digitAddFOM (cin cout : Bool) : FOMFormula emptyLanguage (Fin 3) :=
  -- `b' = b + cin` (with special case `b = n - 1 ∧ cin = true` where `b' = n`)
  match cin, cout with
  | false, false => FOMFormula.addEqFOM 0 1 2
  | false, true =>
      -- `a + b = s + n` iff `∃ r, a + r = n - 1 ∧ ∃ r', r' = r + 1 ∧ s + r' = b`
      FOMFormula.ex (FOMFormula.and
        (FOMFormula.ex (FOMFormula.and (FOMFormula.isMax none)
          (FOMFormula.addEqFOM (some (some 0)) (some none) none)))
        (FOMFormula.ex (FOMFormula.and (FOMFormula.isSucc (some none) none)
          (FOMFormula.addEqFOM (some (some 2)) none (some (some 1))))))
  | true, false =>
      -- `a + b + 1 = s` iff `∃ b', b' = b + 1 ∧ a + b' = s`
      FOMFormula.ex (FOMFormula.and (FOMFormula.isSucc (some 1) none)
        (FOMFormula.addEqFOM (some 0) none (some 2)))
  | true, true =>
      -- `a + b + 1 = s + n` iff `(b = n - 1 ∧ s = a)` or `(∃ b', b' = b + 1 ∧ a + b' = s + n)`
      FOMFormula.or
        (FOMFormula.and (FOMFormula.isMax 1) (FOMFormula.eq 2 0))
        (FOMFormula.ex (FOMFormula.and (FOMFormula.isSucc (some 1) none)
          (FOMFormula.ex (FOMFormula.and
            (FOMFormula.ex (FOMFormula.and (FOMFormula.isMax none)
              (FOMFormula.addEqFOM (some (some (some 0))) (some none) none)))
            (FOMFormula.ex (FOMFormula.and (FOMFormula.isSucc (some none) none)
              (FOMFormula.addEqFOM (some (some (some 2))) none (some (some none)))))))))

theorem isFO_digitAddFOM (cin cout : Bool) : FOMFormula.IsFO (digitAddFOM cin cout) := by
  cases cin <;> cases cout
  · exact FOMFormula.isFO_addEqFOM _ _ _
  · exact ⟨⟨FOMFormula.isFO_isMax _, FOMFormula.isFO_addEqFOM _ _ _⟩,
      ⟨FOMFormula.isFO_isSucc _ _, FOMFormula.isFO_addEqFOM _ _ _⟩⟩
  · exact ⟨FOMFormula.isFO_isSucc _ _, FOMFormula.isFO_addEqFOM _ _ _⟩
  · exact ⟨⟨FOMFormula.isFO_isMax _, FOMFormula.isFO_eq _ _⟩,
      ⟨FOMFormula.isFO_isSucc _ _,
        ⟨⟨FOMFormula.isFO_isMax _, FOMFormula.isFO_addEqFOM _ _ _⟩,
          ⟨FOMFormula.isFO_isSucc _ _, FOMFormula.isFO_addEqFOM _ _ _⟩⟩⟩⟩

theorem realize_digitAddFOM {n : ℕ} (hn : 2 ≤ n) (cin cout : Bool) (v : Fin 3 → Fin n) :
    (digitAddFOM cin cout).Realize v ↔
      (v 0).val + (v 1).val + (if cin then 1 else 0) =
        (v 2).val + (if cout then n else 0) := by
  have hn0 : 0 < n := by omega
  have h0lt := (v 0).isLt
  have h1lt := (v 1).isLt
  have h2lt := (v 2).isLt
  cases cin <;> cases cout
  · simp [digitAddFOM, FOMFormula.realize_addEqFOM hn0]
  · simp only [digitAddFOM, FOMFormula.realize_ex, FOMFormula.realize_and,
      FOMFormula.realize_isMax, FOMFormula.realize_addEqFOM hn0, FOMFormula.realize_isSucc,
      Option.elim_none, Option.elim_some, Bool.false_eq_true, ↓reduceIte, add_zero]
    constructor
    · rintro ⟨r, ⟨mx, hmx, har⟩, r', hr', hsr⟩; omega
    · intro h
      refine ⟨⟨n - 1 - (v 0).val, by omega⟩, ⟨⟨n - 1, by omega⟩, rfl, by dsimp; omega⟩,
        ⟨n - (v 0).val, by omega⟩, by dsimp; omega, by dsimp; omega⟩
  · simp only [digitAddFOM, FOMFormula.realize_ex, FOMFormula.realize_and,
      FOMFormula.realize_isSucc, FOMFormula.realize_addEqFOM hn0, Option.elim_none,
      Option.elim_some, Bool.false_eq_true, ↓reduceIte, add_zero]
    constructor
    · rintro ⟨b', hb', hab⟩; omega
    · intro h
      exact ⟨⟨(v 1).val + 1, by omega⟩, rfl, by dsimp; omega⟩
  · simp only [digitAddFOM, FOMFormula.realize_or, FOMFormula.realize_and,
      FOMFormula.realize_isMax, FOMFormula.realize_eq, FOMFormula.realize_ex,
      FOMFormula.realize_isSucc, FOMFormula.realize_addEqFOM hn0, Option.elim_none,
      Option.elim_some, ↓reduceIte, Fin.ext_iff]
    constructor
    · rintro (⟨hb, hs⟩ | ⟨b', hb', r, ⟨mx, hmx, har⟩, r', hr', hsr⟩) <;> omega
    · intro h
      by_cases hb : (v 1).val = n - 1
      · exact Or.inl ⟨hb, by omega⟩
      · refine Or.inr ⟨⟨(v 1).val + 1, by omega⟩, rfl,
          ⟨n - 1 - (v 0).val, by omega⟩, ⟨⟨n - 1, by omega⟩, rfl, by dsimp; omega⟩,
          ⟨n - (v 0).val, by omega⟩, by dsimp; omega, by dsimp; omega⟩

/-- Base-`n` addition with carry-in `cin` and carry-out `cout` on `H`-tuples (`n ≥ 2`). -/
noncomputable def tupleAddCarryFOM :
    (H : ℕ) → Bool → Bool → FOMFormula emptyLanguage ((Fin H ⊕ Fin H) ⊕ Fin H)
  | 0, cin, cout => if cin = cout then .top else .bot
  | H + 1, cin, cout =>
      -- `Fin.cons` splits off the most-significant digit `0` and tail `Fin H`
      let step (cmid : Bool) :
          FOMFormula emptyLanguage ((Fin (H + 1) ⊕ Fin (H + 1)) ⊕ Fin (H + 1)) :=
        FOMFormula.and
          ((digitAddFOM cmid cout).relabel fun
            | 0 => .inl (.inl 0)
            | 1 => .inl (.inr 0)
            | 2 => .inr 0)
          ((tupleAddCarryFOM H cin cmid).relabel
            (Sum.map (Sum.map Fin.succ Fin.succ) Fin.succ))
      FOMFormula.or (step false) (step true)

theorem isFO_tupleAddCarryFOM : ∀ H cin cout, FOMFormula.IsFO (tupleAddCarryFOM H cin cout)
  | 0, cin, cout => by unfold tupleAddCarryFOM; split_ifs <;> simp
  | H + 1, cin, cout =>
      ⟨⟨FOMFormula.isFO_relabel _ _ (isFO_digitAddFOM false cout),
        FOMFormula.isFO_relabel _ _ (isFO_tupleAddCarryFOM H cin false)⟩,
       ⟨FOMFormula.isFO_relabel _ _ (isFO_digitAddFOM true cout),
        FOMFormula.isFO_relabel _ _ (isFO_tupleAddCarryFOM H cin true)⟩⟩

private theorem lexRank_succ_decomp {n H : ℕ} (x : Fin (H + 1) → Fin n) :
    lexRank x = (x 0).val * n ^ H + lexRank (x ∘ Fin.succ) := by
  rw [Cslib.Logic.FO.Ordered.lexRank_apply, Cslib.Logic.FO.Ordered.lexRank_apply,
    Fin.sum_univ_succ]
  simp [Fin.rev_succ]

theorem realize_tupleAddCarryFOM {n : ℕ} (hn : 2 ≤ n) :
    ∀ (H : ℕ) (cin cout : Bool) (x y z : Fin H → Fin n),
      (tupleAddCarryFOM H cin cout).Realize (Sum.elim (Sum.elim x y) z) ↔
        lexRank x + lexRank y + (if cin then 1 else 0) =
          lexRank z + (if cout then n ^ H else 0)
  | 0, cin, cout, x, y, z => by
      have hx : lexRank x = 0 := by simp [Cslib.Logic.FO.Ordered.lexRank_apply]
      have hy : lexRank y = 0 := by simp [Cslib.Logic.FO.Ordered.lexRank_apply]
      have hz : lexRank z = 0 := by simp [Cslib.Logic.FO.Ordered.lexRank_apply]
      unfold tupleAddCarryFOM
      cases cin <;> cases cout <;> simp [hx, hy, hz]
  | H + 1, cin, cout, x, y, z => by
      unfold tupleAddCarryFOM
      simp only [FOMFormula.realize_or, FOMFormula.realize_and, FOMFormula.realize_relabel]
      have hcomp_tail : (Sum.elim (Sum.elim x y) z ∘
          Sum.map (Sum.map Fin.succ Fin.succ) Fin.succ) =
          Sum.elim (Sum.elim (x ∘ Fin.succ) (y ∘ Fin.succ)) (z ∘ Fin.succ) := by
        funext u; rcases u with (u | u) | u <;> rfl
      rw [hcomp_tail, realize_tupleAddCarryFOM hn H cin false,
        realize_tupleAddCarryFOM hn H cin true,
        realize_digitAddFOM hn false cout, realize_digitAddFOM hn true cout]
      simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
      rw [lexRank_succ_decomp x, lexRank_succ_decomp y, lexRank_succ_decomp z, pow_succ]
      have hxt := Cslib.Logic.FO.Ordered.lexRank_lt (x ∘ Fin.succ)
      have hyt := Cslib.Logic.FO.Ordered.lexRank_lt (y ∘ Fin.succ)
      have hzt := Cslib.Logic.FO.Ordered.lexRank_lt (z ∘ Fin.succ)
      have hpow : 0 < n ^ H := Nat.pow_pos (by omega)
      constructor
      · rintro (⟨hd, ht⟩ | ⟨hd, ht⟩)
        · cases cout <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hd ht ⊢ <;>
            nlinarith
        · cases cout <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hd ht ⊢ <;>
            nlinarith
      · intro heq
        by_cases hcarry : lexRank (x ∘ Fin.succ) + lexRank (y ∘ Fin.succ) +
            (if cin then 1 else 0) < n ^ H
        · left
          have ht : lexRank (x ∘ Fin.succ) + lexRank (y ∘ Fin.succ) + (if cin then 1 else 0) =
              lexRank (z ∘ Fin.succ) := by
            have hmod : (lexRank (x ∘ Fin.succ) + lexRank (y ∘ Fin.succ) +
                (if cin then 1 else 0)) % n ^ H = lexRank (z ∘ Fin.succ) % n ^ H := by
              have h1 := congrArg (· % n ^ H) heq
              cases cout <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h1
              · have hL : (x 0).val * n ^ H + lexRank (x ∘ Fin.succ) +
                    ((y 0).val * n ^ H + lexRank (y ∘ Fin.succ)) + (if cin then 1 else 0) =
                    (lexRank (x ∘ Fin.succ) + lexRank (y ∘ Fin.succ) + (if cin then 1 else 0)) +
                      ((x 0).val + (y 0).val) * n ^ H := by ring
                have hR : (z 0).val * n ^ H + lexRank (z ∘ Fin.succ) =
                    lexRank (z ∘ Fin.succ) + (z 0).val * n ^ H := by ring
                rw [hL, hR, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at h1
                exact h1
              · have hL : (x 0).val * n ^ H + lexRank (x ∘ Fin.succ) +
                    ((y 0).val * n ^ H + lexRank (y ∘ Fin.succ)) + (if cin then 1 else 0) =
                    (lexRank (x ∘ Fin.succ) + lexRank (y ∘ Fin.succ) + (if cin then 1 else 0)) +
                      ((x 0).val + (y 0).val) * n ^ H := by ring
                have hR : (z 0).val * n ^ H + lexRank (z ∘ Fin.succ) + n ^ H * n =
                    lexRank (z ∘ Fin.succ) + ((z 0).val + n) * n ^ H := by ring
                rw [hL, hR, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at h1
                exact h1
            rwa [Nat.mod_eq_of_lt hcarry, Nat.mod_eq_of_lt hzt] at hmod
          refine ⟨?_, by simpa using ht⟩
          cases cout <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at heq ⊢ <;> nlinarith
        · right
          have ht : lexRank (x ∘ Fin.succ) + lexRank (y ∘ Fin.succ) + (if cin then 1 else 0) =
              lexRank (z ∘ Fin.succ) + n ^ H := by
            have hge : n ^ H ≤ lexRank (x ∘ Fin.succ) + lexRank (y ∘ Fin.succ) +
                (if cin then 1 else 0) := Nat.le_of_not_lt hcarry
            have hsublt : lexRank (x ∘ Fin.succ) + lexRank (y ∘ Fin.succ) +
                (if cin then 1 else 0) - n ^ H < n ^ H := by
              cases cin <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] <;> omega
            have hmod : (lexRank (x ∘ Fin.succ) + lexRank (y ∘ Fin.succ) +
                (if cin then 1 else 0) - n ^ H) % n ^ H = lexRank (z ∘ Fin.succ) % n ^ H := by
              have h1 := congrArg (· % n ^ H) heq
              have hdist : ((x 0).val + (y 0).val + 1) * n ^ H =
                  (x 0).val * n ^ H + (y 0).val * n ^ H + n ^ H := by ring
              cases cout <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h1
              · have hL : (x 0).val * n ^ H + lexRank (x ∘ Fin.succ) +
                    ((y 0).val * n ^ H + lexRank (y ∘ Fin.succ)) + (if cin then 1 else 0) =
                    (lexRank (x ∘ Fin.succ) + lexRank (y ∘ Fin.succ) +
                      (if cin then 1 else 0) - n ^ H) + ((x 0).val + (y 0).val + 1) * n ^ H := by
                  rw [hdist]; omega
                have hR : (z 0).val * n ^ H + lexRank (z ∘ Fin.succ) =
                    lexRank (z ∘ Fin.succ) + (z 0).val * n ^ H := by ring
                rw [hL, hR, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at h1
                exact h1
              · have hL : (x 0).val * n ^ H + lexRank (x ∘ Fin.succ) +
                    ((y 0).val * n ^ H + lexRank (y ∘ Fin.succ)) + (if cin then 1 else 0) =
                    (lexRank (x ∘ Fin.succ) + lexRank (y ∘ Fin.succ) +
                      (if cin then 1 else 0) - n ^ H) + ((x 0).val + (y 0).val + 1) * n ^ H := by
                  rw [hdist]; omega
                have hR : (z 0).val * n ^ H + lexRank (z ∘ Fin.succ) + n ^ H * n =
                    lexRank (z ∘ Fin.succ) + ((z 0).val + n) * n ^ H := by ring
                rw [hL, hR, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at h1
                exact h1
            rw [Nat.mod_eq_of_lt hsublt, Nat.mod_eq_of_lt hzt] at hmod
            omega
          refine ⟨?_, by simpa using ht⟩
          cases cout <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at heq ⊢ <;> nlinarith

/-- Pure `IsFO` formula expressing `lexRank x + lexRank y = lexRank z` on `H`-tuples (`n ≥ 2`). -/
noncomputable def tupleAddFOM (H : ℕ) : FOMFormula emptyLanguage ((Fin H ⊕ Fin H) ⊕ Fin H) :=
  tupleAddCarryFOM H false false

theorem isFO_tupleAddFOM (H : ℕ) : FOMFormula.IsFO (tupleAddFOM H) :=
  isFO_tupleAddCarryFOM H false false

theorem realize_tupleAddFOM {n : ℕ} (hn : 2 ≤ n) (H : ℕ) (x y z : Fin H → Fin n) :
    (tupleAddFOM H).Realize (Sum.elim (Sum.elim x y) z) ↔
      lexRank x + lexRank y = lexRank z := by
  simpa [tupleAddFOM] using realize_tupleAddCarryFOM hn H false false x y z

/-- Pure `IsFO` formula expressing `lexRank y = c * lexRank x` for constant `c : ℕ` (`n ≥ 2`). -/
noncomputable def tupleMulConstFOM (H : ℕ) : ℕ → FOMFormula emptyLanguage (Fin H ⊕ Fin H)
  | 0 => (tupleIsZeroFOM H).relabel Sum.inr
  | c + 1 =>
      FOMFormula.exs H (FOMFormula.and
        ((tupleMulConstFOM H c).relabel (Sum.elim (fun i => .inl (.inl i)) Sum.inr))
        ((tupleAddFOM H).relabel
          (Sum.elim (Sum.elim Sum.inr (fun i => .inl (.inl i))) (fun i => .inl (.inr i)))))

theorem isFO_tupleMulConstFOM (H : ℕ) : ∀ c, FOMFormula.IsFO (tupleMulConstFOM H c)
  | 0 => FOMFormula.isFO_relabel _ _ (isFO_tupleIsZeroFOM H)
  | c + 1 =>
      FOMFormula.isFO_exs _ _
        ⟨FOMFormula.isFO_relabel _ _ (isFO_tupleMulConstFOM H c),
          FOMFormula.isFO_relabel _ _ (isFO_tupleAddFOM H)⟩

theorem realize_tupleMulConstFOM {n : ℕ} (hn : 2 ≤ n) (H : ℕ) :
    ∀ (c : ℕ) (x y : Fin H → Fin n),
      (tupleMulConstFOM H c).Realize (Sum.elim x y) ↔ lexRank y = c * lexRank x
  | 0, x, y => by
      simp only [tupleMulConstFOM, FOMFormula.realize_relabel, zero_mul]
      exact realize_tupleIsZeroFOM (by omega) H y
  | c + 1, x, y => by
      simp only [tupleMulConstFOM, FOMFormula.realize_exs, FOMFormula.realize_and,
        FOMFormula.realize_relabel]
      have h1 : ∀ w : Fin H → Fin n,
          (Sum.elim (Sum.elim x y) w ∘ Sum.elim (fun i => .inl (.inl i)) Sum.inr) = Sum.elim x w :=
        fun w => by funext z; cases z <;> rfl
      have h2 : ∀ w : Fin H → Fin n,
          (Sum.elim (Sum.elim x y) w ∘
            Sum.elim (Sum.elim Sum.inr (fun i => .inl (.inl i))) (fun i => .inl (.inr i))) =
            Sum.elim (Sum.elim w x) y :=
        fun w => by funext z; rcases z with (z | z) | z <;> rfl
      simp_rw [h1, h2, realize_tupleMulConstFOM hn H c, realize_tupleAddFOM hn H]
      constructor
      · rintro ⟨w, hw, hadd⟩
        rw [hw] at hadd; rw [Nat.succ_mul]; omega
      · intro hy
        have hlt : c * lexRank x < n ^ H := by
          have := Cslib.Logic.FO.Ordered.lexRank_lt y
          rw [Nat.succ_mul] at hy; omega
        let w : Fin H → Fin n := lexEquiv.symm ⟨c * lexRank x, hlt⟩
        have hw : lexRank w = c * lexRank x := by
          change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
        exact ⟨w, hw, by rw [hw, hy, Nat.succ_mul]⟩

/-- Pure `IsFO` formula expressing `lexRank p = n ^ k` on `H`-tuples (`k < H`). -/
noncomputable def isPowNTupleFOM (H k : ℕ) : FOMFormula emptyLanguage (Fin H) :=
  FOMFormula.iAnd fun i : Fin H =>
    if i.rev.val = k then FOMFormula.isOne i else FOMFormula.isZero i

theorem isFO_isPowNTupleFOM (H k : ℕ) : FOMFormula.IsFO (isPowNTupleFOM H k) :=
  FOMFormula.isFO_iAnd _ fun i => by split_ifs <;> simp

theorem realize_isPowNTupleFOM {n H k : ℕ} (hn : 2 ≤ n) (hk : k < H) (p : Fin H → Fin n) :
    (isPowNTupleFOM H k).Realize p ↔ lexRank p = n ^ k := by
  have hn0 : 0 < n := by omega
  simp only [isPowNTupleFOM, FOMFormula.realize_iAnd]
  let i₀ : Fin H := (⟨k, hk⟩ : Fin H).rev
  have hi₀ : i₀.rev.val = k := by simp [i₀]
  have hi₀' : H - (i₀.val + 1) = k := by simpa [Fin.val_rev] using hi₀
  constructor
  · intro h
    rw [Cslib.Logic.FO.Ordered.lexRank_apply]
    rw [Finset.sum_eq_single i₀]
    · have h0 := h i₀
      simp only [hi₀, ↓reduceIte, FOMFormula.realize_isOne] at h0
      simp [h0, hi₀']
    · intro i _ hne
      have hnev : i.rev.val ≠ k := fun heq => hne (by
        have : i.rev = ⟨k, hk⟩ := Fin.ext heq
        have := congrArg Fin.rev this
        simpa [i₀] using this)
      have hi := h i
      simp only [hnev, ↓reduceIte, FOMFormula.realize_isZero] at hi
      simp [hi]
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  · intro hp
    let target : Fin H → Fin n := fun i => if i = i₀ then ⟨1, by omega⟩ else ⟨0, hn0⟩
    have htarget : lexRank target = n ^ k := by
      rw [Cslib.Logic.FO.Ordered.lexRank_apply, Finset.sum_eq_single i₀]
      · simp [target, hi₀']
      · intro i _ hne; simp [target, hne]
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    have heq : p = target := lexEquiv.injective (Fin.ext (hp.trans htarget.symm))
    rw [heq]
    intro i
    by_cases hi : i.rev.val = k
    · have hieq : i = i₀ := by
        have : i.rev = ⟨k, hk⟩ := Fin.ext hi
        have := congrArg Fin.rev this
        simpa [i₀] using this
      simp only [hi, ↓reduceIte]
      simp [hieq, target]
    · have hine : i ≠ i₀ := fun h => hi (by subst h; exact hi₀)
      simp only [hi, ↓reduceIte]
      simp [hine, target]

/-- Pure `IsFO` formula expressing `lexRank t = n ^ k / 2 + 1` on `H`-tuples (`n ≥ 2`, `k < H`,
`2 ≤ H`), the exact threshold for `k`-tuple strict majority. -/
noncomputable def isMajThresholdFOM (H k : ℕ) : FOMFormula emptyLanguage (Fin H) :=
  FOMFormula.exs H (FOMFormula.exs H (FOMFormula.and
    ((isPowNTupleFOM H k).relabel (fun i => .inl (.inr i)))
    (FOMFormula.and
      ((tupleHalfFOM H).relabel (Sum.elim (fun i => .inl (.inr i)) Sum.inr))
      ((tupleSuccFOM H).relabel (Sum.elim Sum.inr (fun i => .inl (.inl i)))))))

theorem isFO_isMajThresholdFOM (H k : ℕ) : FOMFormula.IsFO (isMajThresholdFOM H k) :=
  FOMFormula.isFO_exs _ _ (FOMFormula.isFO_exs _ _
    ⟨FOMFormula.isFO_relabel _ _ (isFO_isPowNTupleFOM H k),
      ⟨FOMFormula.isFO_relabel _ _ (isFO_tupleHalfFOM H),
        FOMFormula.isFO_relabel _ _ (isFO_tupleSuccFOM H)⟩⟩)

theorem realize_isMajThresholdFOM {n H k : ℕ} (hn : 2 ≤ n) (hH : 2 ≤ H) (hk : k < H)
    (t : Fin H → Fin n) :
    (isMajThresholdFOM H k).Realize t ↔ lexRank t = n ^ k / 2 + 1 := by
  simp only [isMajThresholdFOM, FOMFormula.realize_exs, FOMFormula.realize_and,
    FOMFormula.realize_relabel]
  have c1 : ∀ p q : Fin H → Fin n,
      (Sum.elim (Sum.elim t p) q ∘ fun i => .inl (.inr i)) = p :=
    fun _ _ => by funext i; rfl
  have c2 : ∀ p q : Fin H → Fin n,
      (Sum.elim (Sum.elim t p) q ∘ Sum.elim (fun i => .inl (.inr i)) Sum.inr) = Sum.elim p q :=
    fun _ _ => by funext z; cases z <;> rfl
  have c3 : ∀ p q : Fin H → Fin n,
      (Sum.elim (Sum.elim t p) q ∘ Sum.elim Sum.inr (fun i => .inl (.inl i))) = Sum.elim q t :=
    fun _ _ => by funext z; cases z <;> rfl
  simp_rw [c1, c2, c3, realize_isPowNTupleFOM hn hk, realize_tupleHalfFOM hn hH,
    realize_tupleSuccFOM]
  constructor
  · rintro ⟨p, q, hp, hq, ht⟩; omega
  · intro ht
    have hpowlt : n ^ k < n ^ H := Nat.pow_lt_pow_right (by omega) hk
    let p : Fin H → Fin n := lexEquiv.symm ⟨n ^ k, hpowlt⟩
    let q : Fin H → Fin n := lexEquiv.symm ⟨n ^ k / 2, lt_of_le_of_lt (Nat.div_le_self _ _) hpowlt⟩
    have hp : lexRank p = n ^ k := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    have hq : lexRank q = n ^ k / 2 := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    exact ⟨p, q, hp, by rw [hp, hq], by rw [hq, ht]⟩

end Papers.arxiv_1704_08705
