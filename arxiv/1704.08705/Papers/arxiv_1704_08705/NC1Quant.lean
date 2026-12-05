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

public import Papers.arxiv_1704_08705.NC1TreeOps

/-!
# DLOGTIME-Uniform `NC¹` Balanced Quantifier Trees (`ex` and `all`)

Constructs `O(log n)`-depth fan-in-2 binary heap circuits for existential (`ex`) and universal
(`all`) quantification over `UniformBoolNC1MultiFamily`.
-/

public section

namespace Papers.arxiv_1704_08705

open Cslib.Logic.FO.Ordered (lexEquiv lexRank)

namespace UniformBoolNC1MultiFamily

/-! ### Balanced binary heap quantifier tree (`ex` and `all`) in `O(log n)` depth -/

private noncomputable def isBitWidthTuple3FOM : FOMFormula emptyLanguage (Fin 3) :=
  FOMFormula.and (FOMFormula.isZero 0)
    (FOMFormula.and (FOMFormula.isZero 1) (isBitWidthFOM.relabel fun _ => 2))

private theorem isFO_isBitWidthTuple3FOM : FOMFormula.IsFO isBitWidthTuple3FOM :=
  ⟨FOMFormula.isFO_isZero _, ⟨FOMFormula.isFO_isZero _,
    FOMFormula.isFO_relabel _ _ isFO_isBitWidthFOM⟩⟩

private theorem realize_isBitWidthTuple3FOM {n : ℕ} (hn : 2 ≤ n) (h : Fin 3 → Fin n) :
    isBitWidthTuple3FOM.Realize h ↔ lexRank h = bitWidth n := by
  simp only [isBitWidthTuple3FOM, FOMFormula.realize_and, FOMFormula.realize_isZero,
    FOMFormula.realize_relabel]
  have hbw : isBitWidthFOM.Realize (h ∘ fun _ : Fin 1 => (2 : Fin 3)) ↔ (h 2).val = bitWidth n :=
    realize_isBitWidthFOM hn _
  rw [hbw, Cslib.Logic.FO.Ordered.lexRank_apply, Fin.sum_univ_three]
  simp only [Fin.rev, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  have hlt := bitWidth_lt hn
  constructor
  · rintro ⟨h0, h1, h2⟩; simp [h0, h1, h2]
  · intro hr
    have h0 : (h 0).val = 0 := by nlinarith
    have h1 : (h 1).val = 0 := by nlinarith
    exact ⟨h0, h1, by nlinarith⟩

private noncomputable def isPowBFOM : FOMFormula emptyLanguage (Fin 3) :=
  FOMFormula.exs 3 (FOMFormula.and (isBitWidthTuple3FOM.relabel Sum.inr) (tuplePowTwoFOM 3))

private theorem isFO_isPowBFOM : FOMFormula.IsFO isPowBFOM :=
  FOMFormula.isFO_exs _ _ ⟨FOMFormula.isFO_relabel _ _ isFO_isBitWidthTuple3FOM,
    isFO_tuplePowTwoFOM 3⟩

private theorem realize_isPowBFOM {n : ℕ} (hn : 2 ≤ n) (p : Fin 3 → Fin n) :
    isPowBFOM.Realize p ↔ lexRank p = 2 ^ bitWidth n := by
  simp only [isPowBFOM, FOMFormula.realize_exs, FOMFormula.realize_and, FOMFormula.realize_relabel]
  have c1 : ∀ e : Fin 3 → Fin n,
      (Sum.elim p e ∘ (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3)) = e := fun _ => by funext i; rfl
  simp_rw [c1, realize_isBitWidthTuple3FOM hn, realize_tuplePowTwoFOM hn (H := 3) (by decide)]
  constructor
  · rintro ⟨e, he, hp⟩; rw [hp, he]
  · intro hp
    have hlt : bitWidth n < n ^ 3 := by
      have h1 := bitWidth_lt hn
      have h2 : n ≤ n ^ 3 := by rw [pow_three]; nlinarith
      omega
    let e : Fin 3 → Fin n := lexEquiv.symm ⟨bitWidth n, hlt⟩
    have he : lexRank e = bitWidth n := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    exact ⟨e, he, by rw [he, hp]⟩

private noncomputable def isPowB1FOM : FOMFormula emptyLanguage (Fin 3) :=
  FOMFormula.exs 3 (FOMFormula.and (isPowBFOM.relabel Sum.inr)
    ((tupleDoubleAddFOM 3 false).relabel Sum.swap))

private theorem isFO_isPowB1FOM : FOMFormula.IsFO isPowB1FOM :=
  FOMFormula.isFO_exs _ _ ⟨FOMFormula.isFO_relabel _ _ isFO_isPowBFOM,
    FOMFormula.isFO_relabel _ _ (isFO_tupleDoubleAddFOM 3 false)⟩

private theorem realize_isPowB1FOM {n : ℕ} (hn : 2 ≤ n) (p : Fin 3 → Fin n) :
    isPowB1FOM.Realize p ↔ lexRank p = 2 ^ (bitWidth n + 1) := by
  simp only [isPowB1FOM, FOMFormula.realize_exs, FOMFormula.realize_and, FOMFormula.realize_relabel]
  have c1 : ∀ q : Fin 3 → Fin n,
      (Sum.elim p q ∘ (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3)) = q := fun _ => by funext i; rfl
  have c2 : ∀ q : Fin 3 → Fin n, (Sum.elim p q ∘ Sum.swap) = Sum.elim q p :=
    fun _ => by funext z; cases z <;> rfl
  simp_rw [c1, c2, realize_isPowBFOM hn, realize_tupleDoubleAddFOM hn (H := 3) (by decide)]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, pow_succ, mul_comm (2 ^ bitWidth n) 2]
  constructor
  · rintro ⟨q, hq, hp⟩; rw [hp, hq]
  · intro hp
    have hlt : 2 ^ bitWidth n < n ^ 3 := by
      have := two_pow_bitWidth_succ_lt_cube hn; rw [pow_succ] at this; omega
    let q : Fin 3 → Fin n := lexEquiv.symm ⟨2 ^ bitWidth n, hlt⟩
    have hq : lexRank q = 2 ^ bitWidth n := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    exact ⟨q, hq, by rw [hq, hp]⟩

private noncomputable def heapInternalFOM : FOMFormula emptyLanguage (Fin 3) :=
  FOMFormula.and (FOMFormula.not (tupleIsZeroFOM 3))
    (FOMFormula.exs 3 (FOMFormula.and (isPowBFOM.relabel Sum.inr)
      (FOMFormula.tupleLt Sum.inl Sum.inr)))

private theorem isFO_heapInternalFOM : FOMFormula.IsFO heapInternalFOM :=
  ⟨isFO_tupleIsZeroFOM 3, FOMFormula.isFO_exs _ _
    ⟨FOMFormula.isFO_relabel _ _ isFO_isPowBFOM, FOMFormula.isFO_tupleLt _ _⟩⟩

private theorem realize_heapInternalFOM {n : ℕ} (hn : 2 ≤ n) (h : Fin 3 → Fin n) :
    heapInternalFOM.Realize h ↔ 1 ≤ lexRank h ∧ lexRank h < 2 ^ bitWidth n := by
  simp only [heapInternalFOM, FOMFormula.realize_and, FOMFormula.realize_not,
    realize_tupleIsZeroFOM (by omega : 0 < n) 3, FOMFormula.realize_exs, FOMFormula.realize_relabel,
    FOMFormula.realize_tupleLt, Sum.elim_inl, Sum.elim_inr]
  have c1 : ∀ q : Fin 3 → Fin n,
      (Sum.elim h q ∘ (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3)) = q := fun _ => by funext i; rfl
  simp_rw [c1, realize_isPowBFOM hn]
  change (lexRank h ≠ 0 ∧ ∃ q : Fin 3 → Fin n, lexRank q = 2 ^ bitWidth n ∧
    lexRank h < lexRank q) ↔ _
  constructor
  · rintro ⟨hne, q, hq, hlt⟩; omega
  · rintro ⟨h1, hlt⟩
    have hpowlt : 2 ^ bitWidth n < n ^ 3 := by
      have := two_pow_bitWidth_succ_lt_cube hn; rw [pow_succ] at this; omega
    let q : Fin 3 → Fin n := lexEquiv.symm ⟨2 ^ bitWidth n, hpowlt⟩
    have hq : lexRank q = 2 ^ bitWidth n := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    exact ⟨by omega, q, hq, by omega⟩

private noncomputable def heapLeafRangeFOM : FOMFormula emptyLanguage (Fin 3) :=
  FOMFormula.and
    (FOMFormula.exs 3 (FOMFormula.and (isPowBFOM.relabel Sum.inr)
      (FOMFormula.tupleLe Sum.inr Sum.inl)))
    (FOMFormula.exs 3 (FOMFormula.and (isPowB1FOM.relabel Sum.inr)
      (FOMFormula.tupleLt Sum.inl Sum.inr)))

private theorem isFO_heapLeafRangeFOM : FOMFormula.IsFO heapLeafRangeFOM :=
  ⟨FOMFormula.isFO_exs _ _ ⟨FOMFormula.isFO_relabel _ _ isFO_isPowBFOM,
    FOMFormula.isFO_tupleLe _ _⟩,
   FOMFormula.isFO_exs _ _ ⟨FOMFormula.isFO_relabel _ _ isFO_isPowB1FOM,
    FOMFormula.isFO_tupleLt _ _⟩⟩

private theorem realize_heapLeafRangeFOM {n : ℕ} (hn : 2 ≤ n) (h : Fin 3 → Fin n) :
    heapLeafRangeFOM.Realize h ↔
      2 ^ bitWidth n ≤ lexRank h ∧ lexRank h < 2 ^ (bitWidth n + 1) := by
  simp only [heapLeafRangeFOM, FOMFormula.realize_and, FOMFormula.realize_exs,
    FOMFormula.realize_relabel, FOMFormula.realize_tupleLe, FOMFormula.realize_tupleLt,
    Sum.elim_inl, Sum.elim_inr]
  have c1 : ∀ q : Fin 3 → Fin n,
      (Sum.elim h q ∘ (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3)) = q := fun _ => by funext i; rfl
  simp_rw [c1, realize_isPowBFOM hn, realize_isPowB1FOM hn]
  change ((∃ q : Fin 3 → Fin n, lexRank q = 2 ^ bitWidth n ∧ lexRank q ≤ lexRank h) ∧
    (∃ q : Fin 3 → Fin n, lexRank q = 2 ^ (bitWidth n + 1) ∧ lexRank h < lexRank q)) ↔ _
  constructor
  · rintro ⟨⟨q₁, hq₁, hle⟩, ⟨q₂, hq₂, hlt⟩⟩; omega
  · rintro ⟨hle, hlt⟩
    have hp1 : 2 ^ (bitWidth n + 1) < n ^ 3 := two_pow_bitWidth_succ_lt_cube hn
    have hp0 : 2 ^ bitWidth n < n ^ 3 := by rw [pow_succ] at hp1; omega
    let q₁ : Fin 3 → Fin n := lexEquiv.symm ⟨2 ^ bitWidth n, hp0⟩
    let q₂ : Fin 3 → Fin n := lexEquiv.symm ⟨2 ^ (bitWidth n + 1), hp1⟩
    have hq₁ : lexRank q₁ = 2 ^ bitWidth n := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    have hq₂ : lexRank q₂ = 2 ^ (bitWidth n + 1) := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    exact ⟨⟨q₁, hq₁, by omega⟩, ⟨q₂, hq₂, by omega⟩⟩

/-- Pure `IsFO` formula on `(h, a) : (Fin 3 → Fin n) × Fin n` expressing that `h` is a valid
leaf index (`2 ^ B ≤ lexRank h < 2 ^ B + n`) with leaf coordinate `a = lexRank h - 2 ^ B`. -/
private noncomputable def heapValidLeafCoordFOM :
    FOMFormula emptyLanguage (Fin 3 ⊕ Fin 1) :=
  FOMFormula.and (heapLeafRangeFOM.relabel Sum.inl)
    (FOMFormula.exs 3 (FOMFormula.exs 3 (FOMFormula.and
      (isBitWidthTuple3FOM.relabel Sum.inr)
      (FOMFormula.and
        ((tupleClearBitFOM 3).relabel
          (Sum.elim (Sum.elim (fun i => .inl (.inl (.inl i))) (fun i => .inl (.inr i))) Sum.inr))
        (FOMFormula.and (FOMFormula.isZero (.inl (.inr 0)))
          (FOMFormula.and (FOMFormula.isZero (.inl (.inr 1)))
            (FOMFormula.eq (.inl (.inr 2)) (.inl (.inl (.inr 0))))))))))

private theorem isFO_heapValidLeafCoordFOM : FOMFormula.IsFO heapValidLeafCoordFOM :=
  ⟨FOMFormula.isFO_relabel _ _ isFO_heapLeafRangeFOM,
    FOMFormula.isFO_exs _ _ (FOMFormula.isFO_exs _ _
      ⟨FOMFormula.isFO_relabel _ _ isFO_isBitWidthTuple3FOM,
        ⟨FOMFormula.isFO_relabel _ _ (isFO_tupleClearBitFOM 3),
          ⟨FOMFormula.isFO_isZero _, ⟨FOMFormula.isFO_isZero _, FOMFormula.isFO_eq _ _⟩⟩⟩⟩)⟩

private theorem realize_heapValidLeafCoordFOM {n : ℕ} (hn : 2 ≤ n) (h : Fin 3 → Fin n)
    (a : Fin n) :
    heapValidLeafCoordFOM.Realize (Sum.elim h fun _ => a) ↔
      (2 ^ bitWidth n ≤ lexRank h ∧ lexRank h < 2 ^ bitWidth n + n ∧
        a.val = lexRank h - 2 ^ bitWidth n) := by
  simp only [heapValidLeafCoordFOM, FOMFormula.realize_and, FOMFormula.realize_relabel,
    FOMFormula.realize_exs, FOMFormula.realize_isZero, FOMFormula.realize_eq,
    Sum.elim_inl, Sum.elim_inr]
  have c0 : (Sum.elim h (fun _ : Fin 1 => a) ∘ (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 1)) = h := by
    funext i; rfl
  rw [c0, realize_heapLeafRangeFOM hn]
  have c1 : ∀ y e : Fin 3 → Fin n,
      (Sum.elim (Sum.elim (Sum.elim h fun _ : Fin 1 => a) y) e ∘ Sum.inr) = e :=
    fun _ _ => by funext i; rfl
  have c2 : ∀ y e : Fin 3 → Fin n,
      (Sum.elim (Sum.elim (Sum.elim h fun _ : Fin 1 => a) y) e ∘
        Sum.elim (Sum.elim (fun i => .inl (.inl (.inl i))) (fun i => .inl (.inr i))) Sum.inr) =
        Sum.elim (Sum.elim h y) e :=
    fun _ _ => by funext z; rcases z with (z | z) | z <;> rfl
  simp_rw [c1, c2, realize_isBitWidthTuple3FOM hn]
  have hbit_of_range : 2 ^ bitWidth n ≤ lexRank h → lexRank h < 2 ^ (bitWidth n + 1) →
      (lexRank h).testBit (bitWidth n) = true := by
    intro hlo hhi
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    have hdiv : lexRank h / 2 ^ bitWidth n = 1 := by
      have hp : 0 < 2 ^ bitWidth n := Nat.pow_pos (by decide)
      rw [pow_succ] at hhi
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hdiv]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, y, e, he, hclr, hy0, hy1, hy2⟩
    have hbit : (lexRank h).testBit (lexRank e) = true := by
      rw [he]; exact hbit_of_range hlo hhi
    rw [realize_tupleClearBitFOM hn (by decide) h y e hbit, he] at hclr
    have hry : lexRank y = (y 2).val := by
      rw [Cslib.Logic.FO.Ordered.lexRank_apply, Fin.sum_univ_three]
      simp [Fin.rev, hy0, hy1]
    have hylt := (y 2).isLt
    have ha : a.val = (y 2).val := by rw [← hy2]
    exact ⟨hlo, by omega, by omega⟩
  · rintro ⟨hlo, hhi, ha⟩
    have hpow := le_two_pow_bitWidth hn
    have hhi2 : lexRank h < 2 ^ (bitWidth n + 1) := by rw [pow_succ]; omega
    refine ⟨⟨hlo, hhi2⟩, ?_⟩
    have hblt : bitWidth n < n ^ 3 := by
      have h1 := bitWidth_lt hn
      have h2 : n ≤ n ^ 3 := by rw [pow_three]; nlinarith
      omega
    let e : Fin 3 → Fin n := lexEquiv.symm ⟨bitWidth n, hblt⟩
    have he : lexRank e = bitWidth n := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    let y : Fin 3 → Fin n := ![⟨0, by omega⟩, ⟨0, by omega⟩, a]
    have hry : lexRank y = a.val := by
      rw [Cslib.Logic.FO.Ordered.lexRank_apply, Fin.sum_univ_three]
      simp [Fin.rev, y]
    have hbit : (lexRank h).testBit (lexRank e) = true := by
      rw [he]; exact hbit_of_range hlo hhi2
    refine ⟨y, e, he, ?_, rfl, rfl, rfl⟩
    rw [realize_tupleClearBitFOM hn (by decide) h y e hbit, he, hry, ha]

private noncomputable def heapValidLeafFOM : FOMFormula emptyLanguage (Fin 3) :=
  FOMFormula.exs 1 heapValidLeafCoordFOM

private theorem isFO_heapValidLeafFOM : FOMFormula.IsFO heapValidLeafFOM :=
  FOMFormula.isFO_exs _ _ isFO_heapValidLeafCoordFOM

private theorem realize_heapValidLeafFOM {n : ℕ} (hn : 2 ≤ n) (h : Fin 3 → Fin n) :
    heapValidLeafFOM.Realize h ↔
      2 ^ bitWidth n ≤ lexRank h ∧ lexRank h < 2 ^ bitWidth n + n := by
  simp only [heapValidLeafFOM, FOMFormula.realize_exs]
  constructor
  · rintro ⟨a, ha⟩
    have := (realize_heapValidLeafCoordFOM hn h (a 0)).mp (by
      have heq : Sum.elim h a = Sum.elim h (fun _ : Fin 1 => a 0) := by
        funext z; cases z with | inl _ => rfl | inr i => fin_cases i; rfl
      rwa [← heq])
    exact ⟨this.1, this.2.1⟩
  · rintro ⟨hlo, hhi⟩
    let a : Fin n := ⟨lexRank h - 2 ^ bitWidth n, by omega⟩
    refine ⟨fun _ => a, (realize_heapValidLeafCoordFOM hn h a).mpr ⟨hlo, hhi, rfl⟩⟩

private noncomputable def isOneHeapFOM : FOMFormula emptyLanguage (Fin 3) :=
  FOMFormula.and (FOMFormula.isZero 0) (FOMFormula.and (FOMFormula.isZero 1) (FOMFormula.isOne 2))

private theorem isFO_isOneHeapFOM : FOMFormula.IsFO isOneHeapFOM :=
  ⟨FOMFormula.isFO_isZero _, ⟨FOMFormula.isFO_isZero _, FOMFormula.isFO_isOne _⟩⟩

private theorem realize_isOneHeapFOM {n : ℕ} (hn : 2 ≤ n) (h : Fin 3 → Fin n) :
    isOneHeapFOM.Realize h ↔ lexRank h = 1 := by
  simp only [isOneHeapFOM, FOMFormula.realize_and, FOMFormula.realize_isZero,
    FOMFormula.realize_isOne, Cslib.Logic.FO.Ordered.lexRank_apply, Fin.sum_univ_three, Fin.rev,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  constructor
  · rintro ⟨h0, h1, h2⟩; simp [h0, h1, h2]
  · intro hr
    have h0 : (h 0).val = 0 := by nlinarith
    have h1 : (h 1).val = 0 := by nlinarith
    exact ⟨h0, h1, by nlinarith⟩

private noncomputable def padLeafFOM : FOMFormula emptyLanguage (Fin 3) :=
  FOMFormula.and heapLeafRangeFOM (FOMFormula.not heapValidLeafFOM)

private theorem isFO_padLeafFOM : FOMFormula.IsFO padLeafFOM :=
  ⟨isFO_heapLeafRangeFOM, isFO_heapValidLeafFOM⟩

private theorem realize_padLeafFOM {n : ℕ} (hn : 2 ≤ n) (h : Fin 3 → Fin n) :
    padLeafFOM.Realize h ↔ 2 ^ bitWidth n + n ≤ lexRank h ∧ lexRank h < 2 ^ (bitWidth n + 1) := by
  simp only [padLeafFOM, FOMFormula.realize_and, FOMFormula.realize_not,
    realize_heapLeafRangeFOM hn, realize_heapValidLeafFOM hn]
  omega

/-! #### Factored `quantTreeGe2` construction -/

section QuantTreeGe2

variable {m : ℕ} {P : ∀ n, 0 < n → (Fin n → Bool) → (Fin (m + 1) → Fin n) → Prop}

private abbrev qtD (F : UniformBoolNC1MultiFamily (m + 1) P) : ℕ := max F.dim (m + 3)

private def qtToOld (F : UniformBoolNC1MultiFamily (m + 1) P) : Fin F.dim → Fin (qtD F) :=
  fun i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_left _ _)⟩

private def qtToFree (F : UniformBoolNC1MultiFamily (m + 1) P) : Fin m → Fin (qtD F) :=
  fun i => ⟨i.val, lt_of_lt_of_le (by omega) (Nat.le_max_right F.dim (m + 3))⟩

private def qtToHeap (F : UniformBoolNC1MultiFamily (m + 1) P) : Fin 3 → Fin (qtD F) :=
  fun i => ⟨m + i.val, lt_of_lt_of_le (by omega) (Nat.le_max_right F.dim (m + 3))⟩

private def qtMkHeapTuple (F : UniformBoolNC1MultiFamily (m + 1) P) {n : ℕ} (hn : 0 < n)
    (v : Fin m → Fin n) (h : Fin 3 → Fin n) : Fin (qtD F) → Fin n :=
  fun i =>
    if hi : i.val < m then v ⟨i.val, hi⟩
    else if hi2 : i.val < m + 3 then h ⟨i.val - m, by omega⟩
    else ⟨0, hn⟩

private theorem qtMkHeapTuple_comp_toFree (F : UniformBoolNC1MultiFamily (m + 1) P) {n : ℕ}
    (hn : 0 < n) (v : Fin m → Fin n) (h : Fin 3 → Fin n) :
    qtMkHeapTuple F hn v h ∘ qtToFree F = v := by
  funext i; simp [qtMkHeapTuple, qtToFree, i.isLt]

private theorem qtMkHeapTuple_comp_toHeap (F : UniformBoolNC1MultiFamily (m + 1) P) {n : ℕ}
    (hn : 0 < n) (v : Fin m → Fin n) (h : Fin 3 → Fin n) :
    qtMkHeapTuple F hn v h ∘ qtToHeap F = h := by
  funext i
  simp only [Function.comp_apply, qtMkHeapTuple, qtToHeap, show ¬ m + i.val < m by omega,
    show m + i.val < m + 3 by omega, ↓reduceDIte]
  exact congrArg h (Fin.ext (by dsimp; omega))

private def qtTagEquiv (F : UniformBoolNC1MultiFamily (m + 1) P) :
    Fin (F.tags + 2) ≃ (Fin F.tags ⊕ Unit) ⊕ Unit :=
  (finSuccEquivLast.trans (Equiv.optionEquivSumPUnit _)).trans
    ((finSuccEquivLast.trans (Equiv.optionEquivSumPUnit _)).sumCongr (Equiv.refl Unit))

private def qtHeapTag (F : UniformBoolNC1MultiFamily (m + 1) P) : Fin (F.tags + 2) :=
  (qtTagEquiv F).symm (.inl (.inr ()))

private def qtRootTag (F : UniformBoolNC1MultiFamily (m + 1) P) : Fin (F.tags + 2) :=
  (qtTagEquiv F).symm (.inr ())

private noncomputable def qtCirc (isAnd : Bool) (F : UniformBoolNC1MultiFamily (m + 1) P)
    (n : ℕ) (hn : 0 < n) : BoolNC1Circuit (Fin (F.tags + 2) × (Fin (qtD F) → Fin n)) n :=
  let B := bitWidth n
  let d0 := (F.circuit n hn).depth
  if hn2 : 2 ≤ n then
    have hcube : 2 ^ (B + 1) < n ^ 3 := two_pow_bitWidth_succ_lt_cube hn2
    { depth := d0 + B + 2
      level := fun g => match qtTagEquiv F g.1 with
        | .inl (.inl s) =>
            ⟨((F.circuit n hn).level (s, g.2 ∘ qtToOld F)).val, by
              have := ((F.circuit n hn).level (s, g.2 ∘ qtToOld F)).isLt; omega⟩
        | .inl (.inr ()) =>
            let r := lexRank (g.2 ∘ qtToHeap F)
            if 1 ≤ r ∧ r < 2 ^ B then ⟨d0 + 1 + (B - Nat.log 2 r), by omega⟩
            else if 2 ^ B ≤ r ∧ r < 2 ^ B + n then ⟨d0 + 1, by omega⟩
            else ⟨0, by omega⟩
        | .inr () => Fin.last (d0 + B + 2)
      kind := fun g => match qtTagEquiv F g.1 with
        | .inl (.inl s) => (F.circuit n hn).kind (s, g.2 ∘ qtToOld F)
        | .inl (.inr ()) =>
            let r := lexRank (g.2 ∘ qtToHeap F)
            if 1 ≤ r ∧ r < 2 ^ B then (if isAnd then .and else .or)
            else if 2 ^ B ≤ r ∧ r < 2 ^ B + n then .and
            else if 2 ^ B + n ≤ r ∧ r < 2 ^ (B + 1) then .const isAnd
            else .const false
        | .inr () => .and
      inputPos := fun g => match qtTagEquiv F g.1 with
        | .inl (.inl s) => (F.circuit n hn).inputPos (s, g.2 ∘ qtToOld F)
        | .inl (.inr ()) => ⟨0, hn⟩
        | .inr () => ⟨0, hn⟩
      child := fun g p => match qtTagEquiv F g.1 with
        | .inl (.inl s) =>
            let ch := (F.circuit n hn).child (s, g.2 ∘ qtToOld F) p
            ((qtTagEquiv F).symm (.inl (.inl ch.1)), padTuple (d := qtD F) hn ch.2)
        | .inl (.inr ()) =>
            let r := lexRank (g.2 ∘ qtToHeap F)
            if hr : 1 ≤ r ∧ r < 2 ^ B then
              let r' := 2 * r + p.val
              have hr' : r' < n ^ 3 := by
                have hp2 := p.isLt; rw [pow_succ] at hcube; omega
              (qtHeapTag F, qtMkHeapTuple F hn (g.2 ∘ qtToFree F) (lexEquiv.symm ⟨r', hr'⟩))
            else if hl : 2 ^ B ≤ r ∧ r < 2 ^ B + n then
              let a : Fin n := ⟨r - 2 ^ B, by omega⟩
              ((qtTagEquiv F).symm (.inl (.inl F.outTag)),
                padTuple (d := qtD F) hn (Fin.snoc (g.2 ∘ qtToFree F) a))
            else g
        | .inr () =>
            have h1 : 1 < n ^ 3 := by rw [pow_three]; nlinarith
            (qtHeapTag F, qtMkHeapTuple F hn (g.2 ∘ qtToFree F) (lexEquiv.symm ⟨1, h1⟩))
      level_lt_left := fun g hg => by
        cases ht : qtTagEquiv F g.1 with
        | inl ab => cases ab with
          | inl s =>
              simp only [ht] at hg ⊢
              rw [Fin.lt_def]; dsimp only
              have hlt := (F.circuit n hn).level_lt_left (s, g.2 ∘ qtToOld F) hg
              have hpad : padTuple (d := qtD F) hn
                  ((F.circuit n hn).child (s, g.2 ∘ qtToOld F) 0).2 ∘ qtToOld F =
                  ((F.circuit n hn).child (s, g.2 ∘ qtToOld F) 0).2 :=
                funext fun i => by simp [padTuple_apply, qtToOld, i.isLt]
              simp only [Equiv.apply_symm_apply, hpad]; exact hlt
          | inr _ =>
              simp only [ht] at hg ⊢
              by_cases hr : 1 ≤ lexRank (g.2 ∘ qtToHeap F) ∧ lexRank (g.2 ∘ qtToHeap F) < 2 ^ B
              · have h2r_rank : lexRank (qtMkHeapTuple F hn (g.2 ∘ qtToFree F)
                    (lexEquiv.symm ⟨2 * lexRank (g.2 ∘ qtToHeap F) + (0 : Fin 2).val, by
                      rw [pow_succ] at hcube; omega⟩) ∘ qtToHeap F) =
                    2 * lexRank (g.2 ∘ qtToHeap F) := by
                  rw [qtMkHeapTuple_comp_toHeap]
                  change (lexEquiv (lexEquiv.symm _)).val = _
                  rw [lexEquiv.apply_symm_apply]; simp
                have hlog_lt : Nat.log 2 (lexRank (g.2 ∘ qtToHeap F)) < B :=
                  (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hr.2
                have hlog_2r : Nat.log 2 (2 * lexRank (g.2 ∘ qtToHeap F)) =
                    Nat.log 2 (lexRank (g.2 ∘ qtToHeap F)) + 1 := by
                  rw [mul_comm, Nat.log_mul_base (by decide) (by omega)]
                simp only [hr, and_self, ↓reduceDIte, ↓reduceIte, qtHeapTag,
                  Equiv.apply_symm_apply, h2r_rank]
                rw [Fin.lt_def]
                split_ifs <;> (dsimp only; omega)
              · by_cases hl : 2 ^ B ≤ lexRank (g.2 ∘ qtToHeap F) ∧
                    lexRank (g.2 ∘ qtToHeap F) < 2 ^ B + n
                · simp only [hr, hl, and_self, ↓reduceDIte, ↓reduceIte, Equiv.apply_symm_apply]
                  rw [Fin.lt_def]; dsimp only
                  exact Nat.lt_of_lt_of_le (Fin.isLt _) (by omega)
                · simp only [hr, hl, ↓reduceIte] at hg
                  split_ifs at hg <;> rcases hg with h | h | h <;> cases h
        | inr _ =>
            rw [Fin.lt_def]
            simp only [qtHeapTag, Equiv.apply_symm_apply, Fin.val_last]
            dsimp only [B, d0]
            split_ifs <;> (dsimp only; omega)
      level_lt_right := fun g hg => by
        cases ht : qtTagEquiv F g.1 with
        | inl ab => cases ab with
          | inl s =>
              simp only [ht] at hg ⊢
              rw [Fin.lt_def]; dsimp only
              have hlt := (F.circuit n hn).level_lt_right (s, g.2 ∘ qtToOld F) hg
              have hpad : padTuple (d := qtD F) hn
                  ((F.circuit n hn).child (s, g.2 ∘ qtToOld F) 1).2 ∘ qtToOld F =
                  ((F.circuit n hn).child (s, g.2 ∘ qtToOld F) 1).2 :=
                funext fun i => by simp [padTuple_apply, qtToOld, i.isLt]
              simp only [Equiv.apply_symm_apply, hpad]; exact hlt
          | inr _ =>
              simp only [ht] at hg ⊢
              by_cases hr : 1 ≤ lexRank (g.2 ∘ qtToHeap F) ∧ lexRank (g.2 ∘ qtToHeap F) < 2 ^ B
              · have h2r_rank : lexRank (qtMkHeapTuple F hn (g.2 ∘ qtToFree F)
                    (lexEquiv.symm ⟨2 * lexRank (g.2 ∘ qtToHeap F) + (1 : Fin 2).val, by
                      rw [pow_succ] at hcube; omega⟩) ∘ qtToHeap F) =
                    2 * lexRank (g.2 ∘ qtToHeap F) + 1 := by
                  rw [qtMkHeapTuple_comp_toHeap]
                  change (lexEquiv (lexEquiv.symm _)).val = _
                  rw [lexEquiv.apply_symm_apply]; simp
                have hlog_lt : Nat.log 2 (lexRank (g.2 ∘ qtToHeap F)) < B :=
                  (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hr.2
                have hlog_2r1 : Nat.log 2 (2 * lexRank (g.2 ∘ qtToHeap F) + 1) =
                    Nat.log 2 (lexRank (g.2 ∘ qtToHeap F)) + 1 := by
                  have h1 : 2 ^ (Nat.log 2 (lexRank (g.2 ∘ qtToHeap F)) + 1) ≤
                      2 * lexRank (g.2 ∘ qtToHeap F) + 1 := by
                    rw [pow_succ]
                    have := Nat.pow_log_le_self 2 (by omega : lexRank (g.2 ∘ qtToHeap F) ≠ 0)
                    omega
                  have h2 : 2 * lexRank (g.2 ∘ qtToHeap F) + 1 <
                      2 ^ (Nat.log 2 (lexRank (g.2 ∘ qtToHeap F)) + 1 + 1) := by
                    rw [pow_succ, pow_succ]
                    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2)
                      (lexRank (g.2 ∘ qtToHeap F))
                    rw [pow_succ] at this; omega
                  exact (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr ⟨h1, h2⟩
                simp only [hr, and_self, ↓reduceDIte, ↓reduceIte, qtHeapTag,
                  Equiv.apply_symm_apply, h2r_rank]
                rw [Fin.lt_def]
                split_ifs <;> (dsimp only; omega)
              · by_cases hl : 2 ^ B ≤ lexRank (g.2 ∘ qtToHeap F) ∧
                    lexRank (g.2 ∘ qtToHeap F) < 2 ^ B + n
                · simp only [hr, hl, and_self, ↓reduceDIte, ↓reduceIte, Equiv.apply_symm_apply]
                  rw [Fin.lt_def]; dsimp only
                  exact Nat.lt_of_lt_of_le (Fin.isLt _) (by omega)
                · simp only [hr, hl, ↓reduceIte] at hg
                  split_ifs at hg <;> rcases hg with h | h <;> cases h
        | inr _ =>
            rw [Fin.lt_def]
            simp only [qtHeapTag, Equiv.apply_symm_apply, Fin.val_last]
            dsimp only [B, d0]
            split_ifs <;> (dsimp only; omega) }
  else
    { depth := d0 + B + 2
      level := fun g => match qtTagEquiv F g.1 with
        | .inl (.inl s) =>
            ⟨((F.circuit n hn).level (s, g.2 ∘ qtToOld F)).val, by
              have := ((F.circuit n hn).level (s, g.2 ∘ qtToOld F)).isLt; omega⟩
        | .inl (.inr ()) => ⟨0, by omega⟩
        | .inr () => ⟨0, by omega⟩
      kind := fun g => match qtTagEquiv F g.1 with
        | .inl (.inl s) => (F.circuit n hn).kind (s, g.2 ∘ qtToOld F)
        | .inl (.inr ()) => .const false
        | .inr () => .const false
      inputPos := fun g => match qtTagEquiv F g.1 with
        | .inl (.inl s) => (F.circuit n hn).inputPos (s, g.2 ∘ qtToOld F)
        | .inl (.inr ()) => ⟨0, hn⟩
        | .inr () => ⟨0, hn⟩
      child := fun g p => match qtTagEquiv F g.1 with
        | .inl (.inl s) =>
            let ch := (F.circuit n hn).child (s, g.2 ∘ qtToOld F) p
            ((qtTagEquiv F).symm (.inl (.inl ch.1)), padTuple (d := qtD F) hn ch.2)
        | .inl (.inr ()) => g
        | .inr () => g
      level_lt_left := fun g hg => by
        cases ht : qtTagEquiv F g.1 with
        | inl ab => cases ab with
          | inl s =>
              simp only [ht] at hg ⊢
              rw [Fin.lt_def]; dsimp only
              have hlt := (F.circuit n hn).level_lt_left (s, g.2 ∘ qtToOld F) hg
              have hpad : padTuple (d := qtD F) hn
                  ((F.circuit n hn).child (s, g.2 ∘ qtToOld F) 0).2 ∘ qtToOld F =
                  ((F.circuit n hn).child (s, g.2 ∘ qtToOld F) 0).2 :=
                funext fun i => by simp [padTuple_apply, qtToOld, i.isLt]
              simp only [Equiv.apply_symm_apply, hpad]; exact hlt
          | inr _ => simp only [ht] at hg; rcases hg with h | h | h <;> cases h
        | inr _ => simp only [ht] at hg; rcases hg with h | h | h <;> cases h
      level_lt_right := fun g hg => by
        cases ht : qtTagEquiv F g.1 with
        | inl ab => cases ab with
          | inl s =>
              simp only [ht] at hg ⊢
              rw [Fin.lt_def]; dsimp only
              have hlt := (F.circuit n hn).level_lt_right (s, g.2 ∘ qtToOld F) hg
              have hpad : padTuple (d := qtD F) hn
                  ((F.circuit n hn).child (s, g.2 ∘ qtToOld F) 1).2 ∘ qtToOld F =
                  ((F.circuit n hn).child (s, g.2 ∘ qtToOld F) 1).2 :=
                funext fun i => by simp [padTuple_apply, qtToOld, i.isLt]
              simp only [Equiv.apply_symm_apply, hpad]; exact hlt
          | inr _ => simp only [ht] at hg; rcases hg with h | h <;> cases h
        | inr _ => simp only [ht] at hg; rcases hg with h | h <;> cases h }

private noncomputable def qtEqFreeFOM (F : UniformBoolNC1MultiFamily (m + 1) P) :
    FOMFormula emptyLanguage (Fin (qtD F) ⊕ Fin (qtD F)) :=
  FOMFormula.iAnd fun i : Fin m => FOMFormula.eq (.inl (qtToFree F i)) (.inr (qtToFree F i))

private noncomputable def qtEqSelfFOM (F : UniformBoolNC1MultiFamily (m + 1) P) :
    FOMFormula emptyLanguage (Fin (qtD F) ⊕ Fin (qtD F)) :=
  FOMFormula.iAnd fun i : Fin (qtD F) => FOMFormula.eq (.inl i) (.inr i)

private noncomputable def qtKindFormula (isAnd : Bool) (F : UniformBoolNC1MultiFamily (m + 1) P)
    (t : Fin (F.tags + 2)) (k : BoolNC1GateKind) : FOMFormula emptyLanguage (Fin (qtD F)) :=
  match qtTagEquiv F t with
  | .inl (.inl s) => (F.kindFormula s k).relabel (qtToOld F)
  | .inl (.inr ()) =>
      let hInt := heapInternalFOM.relabel (qtToHeap F)
      let hVal := heapValidLeafFOM.relabel (qtToHeap F)
      let hPad := padLeafFOM.relabel (qtToHeap F)
      let hGe2 := isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (qtD F))
      match k with
      | .and => FOMFormula.and hGe2 (if isAnd then FOMFormula.or hInt hVal else hVal)
      | .or => if isAnd then .bot else FOMFormula.and hGe2 hInt
      | .const true => if isAnd then FOMFormula.and hGe2 hPad else .bot
      | .const false =>
          FOMFormula.or (FOMFormula.not hGe2)
            (FOMFormula.and (FOMFormula.not hInt)
              (FOMFormula.and (FOMFormula.not hVal)
                (if isAnd then FOMFormula.not hPad else .top)))
      | _ => .bot
  | .inr () =>
      match k with
      | .and => isGeTwoFOM.relabel Fin.elim0
      | .const false => isSingletonFOM.relabel Fin.elim0
      | _ => .bot

private theorem qt_kind_isFO (isAnd : Bool) (F : UniformBoolNC1MultiFamily (m + 1) P)
    (t : Fin (F.tags + 2)) (k : BoolNC1GateKind) :
    FOMFormula.IsFO (qtKindFormula isAnd F t k) := by
  unfold qtKindFormula
  cases qtTagEquiv F t with
  | inl ab => cases ab with
    | inl s => exact FOMFormula.isFO_relabel _ _ (F.kind_isFO s k)
    | inr u =>
        cases u
        have hI : FOMFormula.IsFO (heapInternalFOM.relabel (qtToHeap F)) :=
          FOMFormula.isFO_relabel _ _ isFO_heapInternalFOM
        have hV : FOMFormula.IsFO (heapValidLeafFOM.relabel (qtToHeap F)) :=
          FOMFormula.isFO_relabel _ _ isFO_heapValidLeafFOM
        have hP : FOMFormula.IsFO (padLeafFOM.relabel (qtToHeap F)) :=
          FOMFormula.isFO_relabel _ _ isFO_padLeafFOM
        have hG : FOMFormula.IsFO (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (qtD F))) :=
          FOMFormula.isFO_relabel _ _ isFO_isGeTwoFOM
        cases k with
        | input | not => exact FOMFormula.isFO_bot
        | and => cases isAnd <;> [exact ⟨hG, hV⟩; exact ⟨hG, ⟨hI, hV⟩⟩]
        | or => cases isAnd <;> [exact ⟨hG, hI⟩; exact FOMFormula.isFO_bot]
        | const b => cases b with
          | true => cases isAnd <;> [exact FOMFormula.isFO_bot; exact ⟨hG, hP⟩]
          | false => cases isAnd <;>
              [exact ⟨hG, ⟨hI, ⟨hV, FOMFormula.isFO_top⟩⟩⟩;
               exact ⟨hG, ⟨hI, ⟨hV, hP⟩⟩⟩]
  | inr u => cases u; cases k with
    | and => exact FOMFormula.isFO_relabel _ _ isFO_isGeTwoFOM
    | const b => cases b <;> [exact FOMFormula.isFO_relabel _ _ isFO_isSingletonFOM;
        exact FOMFormula.isFO_bot]
    | input | not | or => exact FOMFormula.isFO_bot

private theorem qt_kind_spec (isAnd : Bool) (F : UniformBoolNC1MultiFamily (m + 1) P)
    (n : ℕ) (hn : 0 < n) (t : Fin (F.tags + 2)) (k : BoolNC1GateKind) (u : Fin (qtD F) → Fin n) :
    (qtCirc isAnd F n hn).kind (t, u) = k ↔
      FOMFormula.Realize (qtKindFormula isAnd F t k) u := by
  unfold qtKindFormula
  cases h : qtTagEquiv F t with
  | inl ab => cases ab with
    | inl s =>
        by_cases hn2 : 2 ≤ n <;>
          simpa [qtCirc, hn2, h, FOMFormula.realize_relabel] using
            F.kind_spec n hn s k (u ∘ qtToOld F)
    | inr _ =>
        by_cases hn2 : 2 ≤ n
        · simp only [qtCirc, hn2, ↓reduceDIte, h]
          have hI := realize_heapInternalFOM hn2 (u ∘ qtToHeap F)
          have hV := realize_heapValidLeafFOM hn2 (u ∘ qtToHeap F)
          have hP := realize_padLeafFOM hn2 (u ∘ qtToHeap F)
          have hG : FOMFormula.Realize
              (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (qtD F))) u ↔ True := by
            simp [FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2]
          set r := lexRank (u ∘ qtToHeap F)
          cases k with
          | input | not =>
              simp only [FOMFormula.realize_bot, iff_false]
              cases isAnd <;> (split_ifs <;> simp)
          | and =>
              simp only [FOMFormula.realize_and, hG, true_and]
              cases isAnd
              · simp only [Bool.false_eq_true, ↓reduceIte, FOMFormula.realize_relabel, hV]
                split_ifs <;> simp_all
              · simp only [↓reduceIte, FOMFormula.realize_or, FOMFormula.realize_relabel, hI, hV]
                split_ifs <;> simp_all
          | or =>
              cases isAnd
              · simp only [Bool.false_eq_true, ↓reduceIte, FOMFormula.realize_and, hG, true_and,
                  FOMFormula.realize_relabel, hI]
                split_ifs <;> simp_all
              · simp only [↓reduceIte, FOMFormula.realize_bot, iff_false]
                split_ifs <;> simp
          | const b => cases b with
            | true =>
                cases isAnd
                · simp only [Bool.false_eq_true, ↓reduceIte, FOMFormula.realize_bot, iff_false]
                  split_ifs <;> simp
                · simp only [↓reduceIte, FOMFormula.realize_and, hG, true_and,
                    FOMFormula.realize_relabel, hP]
                  split_ifs <;> simp_all; omega
            | false =>
                simp only [FOMFormula.realize_or, FOMFormula.realize_not, hG, not_true_eq_false,
                  false_or, FOMFormula.realize_and, FOMFormula.realize_relabel, hI, hV]
                cases isAnd
                · simp only [Bool.false_eq_true, ↓reduceIte, FOMFormula.realize_top, and_true]
                  split_ifs <;> simp_all
                · simp only [↓reduceIte, FOMFormula.realize_not, FOMFormula.realize_relabel, hP]
                  split_ifs <;> simp_all
        · simp only [qtCirc, hn2, ↓reduceDIte, h]
          have hG : ¬ FOMFormula.Realize
              (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (qtD F))) u := by
            simp [FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2]
          cases k with
          | const b => cases b with
            | false => simp [hG]
            | true => cases isAnd <;> simp [hG]
          | and => simp [hG]
          | or => cases isAnd <;> simp [hG]
          | input | not => simp
  | inr _ =>
      by_cases hn2 : 2 ≤ n
      · have hn1 : n ≠ 1 := by omega
        simp only [qtCirc, hn2, ↓reduceDIte, h]
        cases k with
        | and => simp [FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2]
        | const b => cases b <;>
            simp [FOMFormula.realize_relabel, realize_isSingletonFOM hn, hn1]
        | input | not | or => simp
      · have hn1 : n = 1 := by omega
        simp only [qtCirc, hn2, ↓reduceDIte, h]
        cases k with
        | and => simp [FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2]
        | const b => cases b <;>
            simp [FOMFormula.realize_relabel, realize_isSingletonFOM hn, hn1]
        | input | not | or => simp

private noncomputable def qtInputFormula (F : UniformBoolNC1MultiFamily (m + 1) P)
    (t : Fin (F.tags + 2)) : FOMFormula emptyLanguage (Fin (qtD F) ⊕ Fin 1) :=
  match qtTagEquiv F t with
  | .inl (.inl s) => (F.inputFormula s).relabel (Sum.map (qtToOld F) id)
  | _ => .bot

private theorem qt_input_spec (isAnd : Bool) (F : UniformBoolNC1MultiFamily (m + 1) P)
    (n : ℕ) (hn : 0 < n) (t : Fin (F.tags + 2)) (u : Fin (qtD F) → Fin n) (i : Fin n)
    (hk : (qtCirc isAnd F n hn).kind (t, u) = .input) :
    (qtCirc isAnd F n hn).inputPos (t, u) = i ↔
      FOMFormula.Realize (qtInputFormula F t) (Sum.elim u fun _ => i) := by
  unfold qtInputFormula
  by_cases hn2 : 2 ≤ n
  · simp only [qtCirc, hn2, ↓reduceDIte] at hk ⊢
    cases h : qtTagEquiv F t with
    | inl ab => cases ab with
      | inl s =>
          simp only [h] at hk ⊢
          rw [FOMFormula.realize_relabel]
          have hc : (Sum.elim u (fun _ : Fin 1 => i) ∘ Sum.map (qtToOld F) id) =
              Sum.elim (u ∘ qtToOld F) (fun _ => i) := by funext z; cases z <;> rfl
          rw [hc]; exact F.input_spec n hn s (u ∘ qtToOld F) i hk
      | inr _ =>
          simp only [h] at hk
          cases isAnd <;> split_ifs at hk
    | inr _ => simp [h] at hk
  · simp only [qtCirc, hn2, ↓reduceDIte] at hk ⊢
    cases h : qtTagEquiv F t with
    | inl ab => cases ab with
      | inl s =>
          simp only [h] at hk ⊢
          rw [FOMFormula.realize_relabel]
          have hc : (Sum.elim u (fun _ : Fin 1 => i) ∘ Sum.map (qtToOld F) id) =
              Sum.elim (u ∘ qtToOld F) (fun _ => i) := by funext z; cases z <;> rfl
          rw [hc]; exact F.input_spec n hn s (u ∘ qtToOld F) i hk
      | inr _ => simp [h] at hk
    | inr _ => simp [h] at hk

private noncomputable def qtChildFormula (F : UniformBoolNC1MultiFamily (m + 1) P)
    (t₁ t₂ : Fin (F.tags + 2)) (p : Fin 2) :
    FOMFormula emptyLanguage (Fin (qtD F) ⊕ Fin (qtD F)) :=
  match qtTagEquiv F t₁, qtTagEquiv F t₂ with
  | .inl (.inl s₁), .inl (.inl s₂) =>
      FOMFormula.and ((F.childFormula s₁ s₂ p).relabel (Sum.map (qtToOld F) (qtToOld F)))
        ((isZeroTailFOM F.dim (qtD F)).relabel Sum.inr)
  | .inl (.inr ()), .inl (.inr ()) =>
      let hGe2 := isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (qtD F) ⊕ Fin (qtD F))
      let hInt := heapInternalFOM.relabel ((Sum.inl : Fin (qtD F) → _) ∘ qtToHeap F)
      let hVal := heapValidLeafFOM.relabel ((Sum.inl : Fin (qtD F) → _) ∘ qtToHeap F)
      let stepInt := FOMFormula.and hGe2 (FOMFormula.and hInt (FOMFormula.and (qtEqFreeFOM F)
        (FOMFormula.and
          ((tupleDoubleAddFOM 3 (p.val = 1)).relabel (Sum.map (qtToHeap F) (qtToHeap F)))
          ((isZeroTailFOM (m + 3) (qtD F)).relabel Sum.inr))))
      let stepSelf := FOMFormula.and
        (FOMFormula.or (FOMFormula.not hGe2)
          (FOMFormula.and (FOMFormula.not hInt) (FOMFormula.not hVal)))
        (qtEqSelfFOM F)
      FOMFormula.or stepInt stepSelf
  | .inl (.inr ()), .inl (.inl s₂) =>
      if s₂ = F.outTag then
        FOMFormula.and (isGeTwoFOM.relabel Fin.elim0)
          (FOMFormula.and (qtEqFreeFOM F)
            (FOMFormula.and
              (heapValidLeafCoordFOM.relabel
                (Sum.elim ((Sum.inl : Fin (qtD F) → _) ∘ qtToHeap F)
                  (fun _ => .inr ⟨m, lt_of_lt_of_le (by omega) (Nat.le_max_right F.dim (m + 3))⟩)))
              ((isZeroTailFOM (m + 1) (qtD F)).relabel Sum.inr)))
      else .bot
  | .inr (), .inl (.inr ()) =>
      FOMFormula.and (isGeTwoFOM.relabel Fin.elim0)
        (FOMFormula.and (qtEqFreeFOM F)
          (FOMFormula.and (isOneHeapFOM.relabel ((Sum.inr : Fin (qtD F) → _) ∘ qtToHeap F))
            ((isZeroTailFOM (m + 3) (qtD F)).relabel Sum.inr)))
  | .inr (), .inr () =>
      FOMFormula.and (isSingletonFOM.relabel Fin.elim0) (qtEqSelfFOM F)
  | _, _ => .bot

private theorem qt_child_isFO (F : UniformBoolNC1MultiFamily (m + 1) P)
    (t₁ t₂ : Fin (F.tags + 2)) (p : Fin 2) :
    FOMFormula.IsFO (qtChildFormula F t₁ t₂ p) := by
  unfold qtChildFormula
  have hEqF : FOMFormula.IsFO (qtEqFreeFOM F) :=
    FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _
  have hEqS : FOMFormula.IsFO (qtEqSelfFOM F) :=
    FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _
  cases qtTagEquiv F t₁ with
  | inl ab₁ => cases ab₁ with
    | inl s₁ => cases qtTagEquiv F t₂ with
      | inl ab₂ => cases ab₂ with
        | inl s₂ =>
            exact ⟨FOMFormula.isFO_relabel _ _ (F.child_isFO s₁ s₂ p),
              FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM _ _)⟩
        | inr _ => exact FOMFormula.isFO_bot
      | inr _ => exact FOMFormula.isFO_bot
    | inr u => cases u; cases qtTagEquiv F t₂ with
      | inl ab₂ => cases ab₂ with
        | inl s₂ =>
            dsimp only; split_ifs
            · exact ⟨FOMFormula.isFO_relabel _ _ isFO_isGeTwoFOM,
                ⟨hEqF, ⟨FOMFormula.isFO_relabel _ _ isFO_heapValidLeafCoordFOM,
                  FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM _ _)⟩⟩⟩
            · exact FOMFormula.isFO_bot
        | inr u =>
            cases u
            exact ⟨⟨FOMFormula.isFO_relabel _ _ isFO_isGeTwoFOM,
              ⟨FOMFormula.isFO_relabel _ _ isFO_heapInternalFOM,
                ⟨hEqF, ⟨FOMFormula.isFO_relabel _ _ (isFO_tupleDoubleAddFOM 3 _),
                  FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM _ _)⟩⟩⟩⟩,
              ⟨⟨FOMFormula.isFO_relabel _ _ isFO_isGeTwoFOM,
                ⟨FOMFormula.isFO_relabel _ _ isFO_heapInternalFOM,
                  FOMFormula.isFO_relabel _ _ isFO_heapValidLeafFOM⟩⟩, hEqS⟩⟩
      | inr _ => exact FOMFormula.isFO_bot
  | inr u => cases u; cases qtTagEquiv F t₂ with
    | inl ab₂ => cases ab₂ with
      | inl _ => exact FOMFormula.isFO_bot
      | inr u =>
          cases u
          exact ⟨FOMFormula.isFO_relabel _ _ isFO_isGeTwoFOM,
            ⟨hEqF, ⟨FOMFormula.isFO_relabel _ _ isFO_isOneHeapFOM,
              FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM _ _)⟩⟩⟩
    | inr u => cases u; exact ⟨FOMFormula.isFO_relabel _ _ isFO_isSingletonFOM, hEqS⟩

private theorem qt_child_spec (isAnd : Bool) (F : UniformBoolNC1MultiFamily (m + 1) P)
    (n : ℕ) (hn : 0 < n) (t₁ t₂ : Fin (F.tags + 2)) (p : Fin 2)
    (u₁ u₂ : Fin (qtD F) → Fin n) :
    (qtCirc isAnd F n hn).child (t₁, u₁) p = (t₂, u₂) ↔
      FOMFormula.Realize (qtChildFormula F t₁ t₂ p) (Sum.elim u₁ u₂) := by
  have hm3 : m + 3 ≤ qtD F := Nat.le_max_right _ _
  unfold qtChildFormula
  cases h1 : qtTagEquiv F t₁ with
  | inl ab₁ => cases ab₁ with
    | inl s₁ => cases h2 : qtTagEquiv F t₂ with
      | inl ab₂ => cases ab₂ with
        | inl s₂ =>
            have hc : (Sum.elim u₁ u₂ ∘ Sum.map (qtToOld F) (qtToOld F)) =
                Sum.elim (u₁ ∘ qtToOld F) (u₂ ∘ qtToOld F) := by funext z; cases z <;> rfl
            by_cases hn2 : 2 ≤ n <;>
              · simp only [qtCirc, hn2, ↓reduceDIte, h1, Prod.mk.injEq,
                  FOMFormula.realize_and, FOMFormula.realize_relabel]
                rw [hc, realize_isZeroTailFOM,
                  ← F.child_spec n hn s₁ s₂ p (u₁ ∘ qtToOld F) (u₂ ∘ qtToOld F)]
                constructor
                · rintro ⟨ht, hu⟩
                  have hs : ((F.circuit n hn).child (s₁, u₁ ∘ qtToOld F) p).1 = s₂ := by
                    have := congrArg (qtTagEquiv F) ht
                    simp only [Equiv.apply_symm_apply, h2] at this
                    injection this with h'; injection h'
                  refine ⟨Prod.ext hs (funext fun i => ?_), fun i hi => by
                    rw [← hu]; simp [padTuple_apply, Nat.not_lt.mpr hi]⟩
                  have hci := congrFun hu (qtToOld F i)
                  simp only [padTuple_apply, qtToOld, i.isLt, ↓reduceDIte] at hci; exact hci
                · rintro ⟨hch, hzero⟩
                  refine ⟨(qtTagEquiv F).injective (by simp [(Prod.mk.inj hch).1, h2]),
                    funext fun i => ?_⟩
                  by_cases hi : i.val < F.dim
                  · rw [(Prod.mk.inj hch).2, padTuple_apply_lt hn _ hi]; rfl
                  · rw [padTuple_apply_ge hn _ (Nat.le_of_not_lt hi)]
                    exact Fin.ext (hzero i (Nat.le_of_not_lt hi)).symm
        | inr _ =>
            by_cases hn2 : 2 ≤ n <;>
              (simp only [qtCirc, hn2, ↓reduceDIte, h1, Prod.mk.injEq, FOMFormula.realize_bot,
                iff_false, not_and];
               intro ht _; have := congrArg (qtTagEquiv F) ht; simp [h2] at this)
      | inr _ =>
          by_cases hn2 : 2 ≤ n <;>
            (simp only [qtCirc, hn2, ↓reduceDIte, h1, Prod.mk.injEq, FOMFormula.realize_bot,
              iff_false, not_and];
             intro ht _; have := congrArg (qtTagEquiv F) ht; simp [h2] at this)
    | inr _ => cases h2 : qtTagEquiv F t₂ with
      | inl ab₂ => cases ab₂ with
        | inl s₂ =>
            by_cases hn2 : 2 ≤ n
            · simp only [qtCirc, hn2, ↓reduceDIte, h1]
              by_cases hs : s₂ = F.outTag
              · subst hs
                simp only [↓reduceIte, FOMFormula.realize_and, FOMFormula.realize_relabel,
                  realize_isGeTwoFOM hn, hn2, true_and, qtEqFreeFOM, FOMFormula.realize_iAnd,
                  FOMFormula.realize_eq, Sum.elim_inl, Sum.elim_inr]
                have cL : (Sum.elim u₁ u₂ ∘
                    Sum.elim ((Sum.inl : Fin (qtD F) → Fin (qtD F) ⊕ Fin (qtD F)) ∘ qtToHeap F)
                      (fun _ : Fin 1 => .inr ⟨m, by omega⟩)) =
                    Sum.elim (u₁ ∘ qtToHeap F) (fun _ : Fin 1 => u₂ ⟨m, by omega⟩) := by
                  funext z; cases z <;> rfl
                rw [cL, realize_heapValidLeafCoordFOM hn2, realize_isZeroTailFOM]
                by_cases hr : 1 ≤ lexRank (u₁ ∘ qtToHeap F) ∧
                    lexRank (u₁ ∘ qtToHeap F) < 2 ^ bitWidth n
                · simp only [hr, and_self, ↓reduceDIte, Prod.mk.injEq, qtHeapTag]
                  constructor
                  · rintro ⟨ht, _⟩
                    have := congrArg (qtTagEquiv F) ht; simp [h2] at this
                  · rintro ⟨_, ⟨hlo, _, _⟩, _⟩; omega
                · by_cases hl : 2 ^ bitWidth n ≤ lexRank (u₁ ∘ qtToHeap F) ∧
                      lexRank (u₁ ∘ qtToHeap F) < 2 ^ bitWidth n + n
                  · have htag : (qtTagEquiv F).symm (.inl (.inl F.outTag)) = t₂ :=
                      (qtTagEquiv F).injective (by simp [h2])
                    simp only [hr, hl, ↓reduceDIte, Prod.mk.injEq, htag, true_and]
                    constructor
                    · intro hu
                      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
                      · have hci := congrFun hu (qtToFree F i)
                        simp only [padTuple_apply, qtToFree,
                          show i.val < m + 1 by omega, ↓reduceDIte] at hci
                        have hidx : (⟨i.val, by omega⟩ : Fin (m + 1)) = Fin.castSucc i := rfl
                        rw [hidx, Fin.snoc_castSucc] at hci; exact hci
                      · have hcm := congrFun hu ⟨m, by omega⟩
                        simp only [padTuple_apply, show m < m + 1 by omega, ↓reduceDIte] at hcm
                        have hidx : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
                        rw [hidx, Fin.snoc_last] at hcm; rw [← hcm]
                      · rw [← hu]; simp [padTuple_apply, Nat.not_lt.mpr hi]
                    · rintro ⟨hfree, ha, htail⟩
                      funext i
                      by_cases hi : i.val < m
                      · simp only [padTuple_apply, show i.val < m + 1 by omega, ↓reduceDIte]
                        have hidx : (⟨i.val, by omega⟩ : Fin (m + 1)) =
                            Fin.castSucc ⟨i.val, hi⟩ := rfl
                        rw [hidx, Fin.snoc_castSucc]; exact hfree ⟨i.val, hi⟩
                      · by_cases him : i.val = m
                        · simp only [padTuple_apply, show i.val < m + 1 by omega, ↓reduceDIte]
                          have hidx : (⟨i.val, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext him
                          rw [hidx, Fin.snoc_last]
                          have him' : i = ⟨m, by omega⟩ := Fin.ext him
                          rw [him']; exact Fin.ext ha.symm
                        · rw [padTuple_apply_ge hn _ (by omega)]
                          exact Fin.ext (htail i (by omega)).symm
                  · simp only [hr, hl, ↓reduceDIte, Prod.mk.injEq]
                    constructor
                    · rintro ⟨ht, _⟩
                      have := congrArg (qtTagEquiv F) ht; simp [h1, h2] at this
                    · rintro ⟨_, ⟨hlo, hhi, _⟩, _⟩; exact absurd ⟨hlo, hhi⟩ hl
              · simp only [hs, ↓reduceIte, FOMFormula.realize_bot, iff_false]
                split_ifs
                · intro h; have := congrArg (fun g => qtTagEquiv F g.1) h
                  simp [qtHeapTag, h2] at this
                · intro h; have := congrArg (fun g => qtTagEquiv F g.1) h
                  simp [h2, Ne.symm hs] at this
                · intro h; have := congrArg (fun g => qtTagEquiv F g.1) h
                  simp [h1, h2] at this
            · simp only [qtCirc, hn2, ↓reduceDIte, h1, Prod.mk.injEq]
              by_cases hs : s₂ = F.outTag
              · simp only [hs, ↓reduceIte, FOMFormula.realize_and, FOMFormula.realize_relabel,
                  realize_isGeTwoFOM hn, hn2, false_and, iff_false, not_and]
                intro ht _; have := congrArg (qtTagEquiv F) ht; simp [h1, h2] at this
              · simp only [hs, ↓reduceIte, FOMFormula.realize_bot, iff_false, not_and]
                intro ht _; have := congrArg (qtTagEquiv F) ht; simp [h1, h2] at this
        | inr _ =>
            have ht12 : t₁ = t₂ := (qtTagEquiv F).injective (h1.trans h2.symm)
            have ht_heap : qtHeapTag F = t₂ := (qtTagEquiv F).injective (by simp [qtHeapTag, h2])
            have cH : (Sum.elim u₁ u₂ ∘ Sum.map (qtToHeap F) (qtToHeap F)) =
                Sum.elim (u₁ ∘ qtToHeap F) (u₂ ∘ qtToHeap F) := by funext z; cases z <;> rfl
            have cL1 : (Sum.elim u₁ u₂ ∘ ((Sum.inl : Fin (qtD F) → _) ∘ qtToHeap F)) =
                u₁ ∘ qtToHeap F := by funext i; rfl
            by_cases hn2 : 2 ≤ n
            · simp only [qtCirc, ↓reduceDIte, h1, FOMFormula.realize_or,
                FOMFormula.realize_and, FOMFormula.realize_not, FOMFormula.realize_relabel,
                realize_isGeTwoFOM hn, hn2, true_and, not_true_eq_false, false_or, cL1, cH,
                realize_heapInternalFOM hn2, realize_heapValidLeafFOM hn2,
                realize_tupleDoubleAddFOM hn2 (H := 3) (by decide), realize_isZeroTailFOM,
                qtEqFreeFOM, qtEqSelfFOM, FOMFormula.realize_iAnd, FOMFormula.realize_eq,
                Sum.elim_inl, Sum.elim_inr]
              by_cases hr : 1 ≤ lexRank (u₁ ∘ qtToHeap F) ∧
                  lexRank (u₁ ∘ qtToHeap F) < 2 ^ bitWidth n
              · have hpv : (if decide (p.val = 1) = true then 1 else 0) = p.val := by
                  fin_cases p <;> rfl
                simp only [hr, ↓reduceDIte, Prod.mk.injEq, ht_heap, true_and,
                  not_true_eq_false, false_and, or_false, hpv]
                constructor
                · intro hu
                  refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
                  · have hci := congrFun hu (qtToFree F i)
                    simp only [qtMkHeapTuple, qtToFree, i.isLt, ↓reduceDIte] at hci; exact hci
                  · have hcomp : u₂ ∘ qtToHeap F =
                        lexEquiv.symm ⟨2 * lexRank (u₁ ∘ qtToHeap F) + p.val, by
                          have hp2 := p.isLt
                          have hc := two_pow_bitWidth_succ_lt_cube hn2
                          rw [pow_succ] at hc; omega⟩ := by
                      rw [← hu, qtMkHeapTuple_comp_toHeap]
                    rw [hcomp]
                    change (lexEquiv (lexEquiv.symm _)).val = _
                    rw [lexEquiv.apply_symm_apply]
                  · rw [← hu]
                    simp [qtMkHeapTuple, show ¬ i.val < m by omega,
                      show ¬ i.val < m + 3 by omega]
                · rintro ⟨hfree, h2r, htail⟩
                  funext i
                  by_cases hi : i.val < m
                  · simp only [qtMkHeapTuple, hi, ↓reduceDIte]; exact hfree ⟨i.val, hi⟩
                  · by_cases hi2 : i.val < m + 3
                    · simp only [qtMkHeapTuple, hi, hi2, ↓reduceDIte]
                      have h2r' : u₂ ∘ qtToHeap F =
                          lexEquiv.symm ⟨2 * lexRank (u₁ ∘ qtToHeap F) + p.val, by
                            have hp2 := p.isLt
                            have hc := two_pow_bitWidth_succ_lt_cube hn2
                            rw [pow_succ] at hc; omega⟩ :=
                        lexEquiv.injective (Fin.ext (by
                          change lexRank (u₂ ∘ qtToHeap F) = (lexEquiv (lexEquiv.symm _)).val
                          rw [lexEquiv.apply_symm_apply]; exact h2r))
                      have hci := congrFun h2r' ⟨i.val - m, by omega⟩
                      simp only [Function.comp_apply, qtToHeap] at hci
                      have hi_eq : (⟨m + (i.val - m), by omega⟩ : Fin (qtD F)) = i :=
                        Fin.ext (by dsimp; omega)
                      rw [hi_eq] at hci; exact hci.symm
                    · simp only [qtMkHeapTuple, hi, hi2, ↓reduceDIte]
                      exact Fin.ext (htail i (by omega)).symm
              · by_cases hl : 2 ^ bitWidth n ≤ lexRank (u₁ ∘ qtToHeap F) ∧
                    lexRank (u₁ ∘ qtToHeap F) < 2 ^ bitWidth n + n
                · simp only [hr, hl, and_self, ↓reduceDIte, Prod.mk.injEq, false_and, false_or,
                    not_true_eq_false, and_false, iff_false, not_and]
                  intro ht _; have := congrArg (qtTagEquiv F) ht; simp [h2] at this
                · simp only [hr, hl, ↓reduceDIte, Prod.mk.injEq, ht12, true_and, false_and,
                    false_or, not_false_eq_true, and_self]
                  exact ⟨fun h i => congrFun h i, fun h => funext h⟩
            · simp only [qtCirc, hn2, ↓reduceDIte, h1]
              simp only [Prod.mk.injEq, ht12, true_and,
                FOMFormula.realize_or, FOMFormula.realize_and, FOMFormula.realize_not,
                FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2, false_and, false_or,
                not_false_eq_true, true_or, true_and, qtEqSelfFOM, FOMFormula.realize_iAnd,
                FOMFormula.realize_eq, Sum.elim_inl, Sum.elim_inr]
              exact ⟨fun h i => congrFun h i, fun h => funext h⟩
      | inr _ =>
          by_cases hn2 : 2 ≤ n
          · simp only [qtCirc, hn2, ↓reduceDIte, h1, FOMFormula.realize_bot, iff_false]
            split_ifs
            · intro h; have := congrArg (fun g => qtTagEquiv F g.1) h
              simp [qtHeapTag, h2] at this
            · intro h; have := congrArg (fun g => qtTagEquiv F g.1) h; simp [h2] at this
            · intro h; have := congrArg (fun g => qtTagEquiv F g.1) h; simp [h1, h2] at this
          · simp only [qtCirc, hn2, ↓reduceDIte, h1, Prod.mk.injEq, FOMFormula.realize_bot,
              iff_false, not_and]
            intro ht _; have := congrArg (qtTagEquiv F) ht; simp [h1, h2] at this
  | inr _ => cases h2 : qtTagEquiv F t₂ with
    | inl ab₂ => cases ab₂ with
      | inl _ =>
          by_cases hn2 : 2 ≤ n <;>
            (simp only [qtCirc, hn2, ↓reduceDIte, h1, Prod.mk.injEq, FOMFormula.realize_bot,
              iff_false, not_and];
             intro ht _; have := congrArg (qtTagEquiv F) ht; simp [qtHeapTag, h1, h2] at this)
      | inr _ =>
          have ht_heap : qtHeapTag F = t₂ := (qtTagEquiv F).injective (by simp [qtHeapTag, h2])
          by_cases hn2 : 2 ≤ n
          · have h1_lt : 1 < n ^ 3 := by rw [pow_three]; nlinarith
            have cR : (Sum.elim u₁ u₂ ∘ ((Sum.inr : Fin (qtD F) → _) ∘ qtToHeap F)) =
                u₂ ∘ qtToHeap F := by funext i; rfl
            simp only [qtCirc, ↓reduceDIte, h1, Prod.mk.injEq, ht_heap, true_and,
              FOMFormula.realize_and, FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2,
              cR, realize_isOneHeapFOM hn2, realize_isZeroTailFOM, qtEqFreeFOM,
              FOMFormula.realize_iAnd, FOMFormula.realize_eq, Sum.elim_inl, Sum.elim_inr]
            constructor
            · intro hu
              refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
              · have hci := congrFun hu (qtToFree F i)
                simp only [qtMkHeapTuple, qtToFree, i.isLt, ↓reduceDIte] at hci; exact hci
              · have hcomp : u₂ ∘ qtToHeap F = lexEquiv.symm ⟨1, h1_lt⟩ := by
                  rw [← hu, qtMkHeapTuple_comp_toHeap]
                rw [hcomp]
                change (lexEquiv (lexEquiv.symm _)).val = _
                rw [lexEquiv.apply_symm_apply]
              · rw [← hu]
                simp [qtMkHeapTuple, show ¬ i.val < m by omega, show ¬ i.val < m + 3 by omega]
            · rintro ⟨hfree, hr1, htail⟩
              funext i
              by_cases hi : i.val < m
              · simp only [qtMkHeapTuple, hi, ↓reduceDIte]; exact hfree ⟨i.val, hi⟩
              · by_cases hi2 : i.val < m + 3
                · simp only [qtMkHeapTuple, hi, hi2, ↓reduceDIte]
                  have h1' : u₂ ∘ qtToHeap F = lexEquiv.symm ⟨1, h1_lt⟩ :=
                    lexEquiv.injective (Fin.ext (by
                      change lexRank (u₂ ∘ qtToHeap F) = (lexEquiv (lexEquiv.symm _)).val
                      rw [lexEquiv.apply_symm_apply]; exact hr1))
                  have hci := congrFun h1' ⟨i.val - m, by omega⟩
                  simp only [Function.comp_apply, qtToHeap] at hci
                  have hi_eq : (⟨m + (i.val - m), by omega⟩ : Fin (qtD F)) = i :=
                    Fin.ext (by dsimp; omega)
                  rw [hi_eq] at hci; exact hci.symm
                · simp only [qtMkHeapTuple, hi, hi2, ↓reduceDIte]
                  exact Fin.ext (htail i (by omega)).symm
          · simp only [qtCirc, hn2, ↓reduceDIte, h1, Prod.mk.injEq, FOMFormula.realize_and,
              FOMFormula.realize_relabel, realize_isGeTwoFOM hn, false_and, iff_false, not_and]
            intro ht _; have := congrArg (qtTagEquiv F) ht; simp [h1, h2] at this
    | inr _ =>
        have ht12 : t₁ = t₂ := (qtTagEquiv F).injective (h1.trans h2.symm)
        by_cases hn2 : 2 ≤ n
        · have hn1 : n ≠ 1 := by omega
          simp only [qtCirc, hn2, ↓reduceDIte, h1, Prod.mk.injEq, FOMFormula.realize_and,
            FOMFormula.realize_relabel, realize_isSingletonFOM hn, hn1, false_and, iff_false,
            not_and]
          intro ht _; have := congrArg (qtTagEquiv F) ht; simp [qtHeapTag, h2] at this
        · have hn1 : n = 1 := by omega
          simp only [qtCirc, hn2, ↓reduceDIte, h1]
          simp only [Prod.mk.injEq, ht12, true_and,
            FOMFormula.realize_and, FOMFormula.realize_relabel, realize_isSingletonFOM hn, hn1,
            true_and, qtEqSelfFOM, FOMFormula.realize_iAnd, FOMFormula.realize_eq,
            Sum.elim_inl, Sum.elim_inr]
          exact ⟨fun h i => congrFun h i, fun h => funext h⟩

private theorem qt_computes (isAnd : Bool) (F : UniformBoolNC1MultiFamily (m + 1) P)
    (n : ℕ) (hn : 0 < n) (x : Fin n → Bool) (v : Fin m → Fin n) :
    (qtCirc isAnd F n hn).evalGate x (qtRootTag F, padTuple (d := qtD F) hn v) = true ↔
      (2 ≤ n ∧ if isAnd then (∀ a : Fin n, P n hn x (Fin.snoc v a))
               else (∃ a : Fin n, P n hn x (Fin.snoc v a))) := by
  have hFdim : F.dim ≤ qtD F := Nat.le_max_left _ _
  by_cases hn2 : 2 ≤ n
  · have hold : ∀ (s : Fin F.tags) (u : Fin (qtD F) → Fin n),
        (qtCirc isAnd F n hn).evalGate x ((qtTagEquiv F).symm (.inl (.inl s)), u) =
          (F.circuit n hn).evalGate x (s, u ∘ qtToOld F) := by
      let S : Fin (F.tags + 2) × (Fin (qtD F) → Fin n) → Prop :=
        fun g => ∃ s, qtTagEquiv F g.1 = .inl (.inl s)
      let proj : ∀ g, S g → Fin F.tags × (Fin F.dim → Fin n) :=
        fun g hg => (hg.choose, g.2 ∘ qtToOld F)
      have hpt : ∀ g (hg : S g), qtTagEquiv F g.1 = .inl (.inl (proj g hg).1) :=
        fun _ hg => hg.choose_spec
      let emb : Fin F.tags × (Fin F.dim → Fin n) → Fin (F.tags + 2) × (Fin (qtD F) → Fin n) :=
        fun h => ((qtTagEquiv F).symm (.inl (.inl h.1)), padTuple (d := qtD F) hn h.2)
      have hemb : ∀ h, S (emb h) := fun h => ⟨h.1, by simp [emb]⟩
      have hpe : ∀ h, proj (emb h) (hemb h) = h := fun h => Prod.ext (by
        have := hpt (emb h) (hemb h); simp only [emb, Equiv.apply_symm_apply] at this
        injection this with h'; injection h' with h''; exact h''.symm)
        (funext fun i => by simp [proj, emb, padTuple_apply, qtToOld, i.isLt])
      have hsim := BoolNC1Circuit.evalGate_eq_of_embed (F.circuit n hn) (qtCirc isAnd F n hn) x
        S proj emb hemb hpe
        (fun g hg => by
          have hL : ∀ {p : Prop} [Decidable p]
              {a : p → BoolNC1Circuit (Fin (F.tags + 2) × (Fin (qtD F) → Fin n)) n}
              {b : ¬ p → BoolNC1Circuit (Fin (F.tags + 2) × (Fin (qtD F) → Fin n)) n} (hp : p),
              ((dite p a b).level g).val = ((a hp).level g).val := by
            intro p hdec a b hp; cases hdec with | isFalse h => exact absurd hp h | isTrue _ => rfl
          unfold qtCirc; dsimp only; rw [hL hn2]; simp only [hpt g hg]; rfl)
        (fun g hg => by simp only [qtCirc, hn2, ↓reduceDIte, hpt g hg]; rfl)
        (fun g hg => by simp only [qtCirc, hn2, ↓reduceDIte, hpt g hg]; rfl)
        (fun g hg _ => by simp only [qtCirc, hn2, ↓reduceDIte, hpt g hg, emb]; rfl)
        (fun g hg _ => by simp only [qtCirc, hn2, ↓reduceDIte, hpt g hg, emb]; rfl)
      intro s u
      have hS : S ((qtTagEquiv F).symm (.inl (.inl s)), u) := ⟨s, by simp⟩
      have h1 := hsim _ hS
      have hpr : proj _ hS = (s, u ∘ qtToOld F) := Prod.ext (by
        have h2 := hpt _ hS; simp only [Equiv.apply_symm_apply] at h2
        injection h2 with h2'; injection h2' with h2''; exact h2''.symm) rfl
      rwa [hpr] at h1
    have hcube := two_pow_bitWidth_succ_lt_cube hn2
    have hheap : ∀ (k : ℕ) (hk : k ≤ bitWidth n) (r : ℕ) (hlo : 2 ^ (bitWidth n - k) ≤ r)
        (hhi : r < 2 ^ (bitWidth n - k + 1)),
        ((qtCirc isAnd F n hn).evalGate x
            (qtHeapTag F, qtMkHeapTuple F hn v (lexEquiv.symm ⟨r, by
              have : 2 ^ (bitWidth n - k + 1) ≤ 2 ^ (bitWidth n + 1) :=
                Nat.pow_le_pow_right (by decide) (by omega)
              omega⟩)) = true) ↔
          (if isAnd then
            ∀ a : Fin n, r * 2 ^ k - 2 ^ bitWidth n ≤ a.val →
              a.val < (r + 1) * 2 ^ k - 2 ^ bitWidth n → P n hn x (Fin.snoc v a)
          else
            ∃ a : Fin n, r * 2 ^ k - 2 ^ bitWidth n ≤ a.val ∧
              a.val < (r + 1) * 2 ^ k - 2 ^ bitWidth n ∧ P n hn x (Fin.snoc v a)) := by
      intro k
      induction k with
      | zero =>
          intro _ r hlo hhi
          simp only [Nat.sub_zero] at hlo hhi
          have hr_lt : r < n ^ 3 := lt_trans hhi hcube
          have hr_rank : lexRank
              (qtMkHeapTuple F hn v (lexEquiv.symm ⟨r, hr_lt⟩) ∘ qtToHeap F) = r := by
            rw [qtMkHeapTuple_comp_toHeap]; change (lexEquiv (lexEquiv.symm _)).val = _
            rw [lexEquiv.apply_symm_apply]
          have hnot_int : ¬ (1 ≤ r ∧ r < 2 ^ bitWidth n) := by omega
          by_cases hval : r < 2 ^ bitWidth n + n
          · have hleaf : 2 ^ bitWidth n ≤ r ∧ r < 2 ^ bitWidth n + n := ⟨hlo, hval⟩
            let a₀ : Fin n := ⟨r - 2 ^ bitWidth n, by omega⟩
            have hch : ∀ p, (qtCirc isAnd F n hn).child
                (qtHeapTag F, qtMkHeapTuple F hn v (lexEquiv.symm ⟨r, hr_lt⟩)) p =
                ((qtTagEquiv F).symm (.inl (.inl F.outTag)),
                  padTuple (d := qtD F) hn (Fin.snoc v a₀)) := fun _ => by
              simp [qtCirc, hn2, qtHeapTag, hr_rank, hnot_int, hleaf, qtMkHeapTuple_comp_toFree, a₀]
            have hp : padTuple (d := qtD F) hn (Fin.snoc v a₀) ∘ qtToOld F =
                padTuple (d := F.dim) hn (Fin.snoc v a₀) := padTuple_proj_eq hn hFdim _
            rw [(qtCirc isAnd F n hn).evalGate_and x (by
              simp [qtCirc, hn2, qtHeapTag, hr_rank, hnot_int, hleaf])]
            simp only [hch, Bool.and_self]
            rw [hold, hp, F.computes]
            cases isAnd with
            | true =>
                simp only [↓reduceIte, pow_zero, mul_one]
                constructor
                · intro hP a ha1 ha2
                  have : a = a₀ := Fin.ext (by dsimp [a₀]; omega)
                  rwa [this]
                · intro hall; exact hall a₀ (by dsimp [a₀]; omega) (by dsimp [a₀]; omega)
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one]
                constructor
                · intro hP; exact ⟨a₀, by dsimp [a₀]; omega, by dsimp [a₀]; omega, hP⟩
                · rintro ⟨a, ha1, ha2, hP⟩
                  have : a = a₀ := Fin.ext (by dsimp [a₀]; omega)
                  rwa [← this]
          · have hnot_leaf : ¬ (2 ^ bitWidth n ≤ r ∧ r < 2 ^ bitWidth n + n) := by omega
            have hpad : 2 ^ bitWidth n + n ≤ r ∧ r < 2 ^ (bitWidth n + 1) := ⟨by omega, hhi⟩
            rw [(qtCirc isAnd F n hn).evalGate_const x (b := isAnd) (by
              simp [qtCirc, hn2, qtHeapTag, hr_rank, hnot_int, hnot_leaf, hpad])]
            cases isAnd with
            | true =>
                simp only [↓reduceIte, pow_zero, mul_one, true_iff]
                intro a ha1 _; have := a.isLt; omega
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one, false_iff, not_exists]
                intro a ⟨ha1, _, _⟩; have := a.isLt; omega
      | succ k ih =>
          intro hk r hlo hhi
          have hBk : bitWidth n - (k + 1) + 1 = bitWidth n - k := by omega
          have hr_ltB : r < 2 ^ bitWidth n := lt_of_lt_of_le hhi
            (Nat.pow_le_pow_right (by decide) (by omega))
          have hr_pos : 1 ≤ r := le_trans (Nat.one_le_pow _ _ (by decide)) hlo
          have hr_int : 1 ≤ r ∧ r < 2 ^ bitWidth n := ⟨hr_pos, hr_ltB⟩
          have hr_lt : r < n ^ 3 := by
            have : 2 ^ bitWidth n ≤ 2 ^ (bitWidth n + 1) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hr_rank : lexRank
              (qtMkHeapTuple F hn v (lexEquiv.symm ⟨r, hr_lt⟩) ∘ qtToHeap F) = r := by
            rw [qtMkHeapTuple_comp_toHeap]; change (lexEquiv (lexEquiv.symm _)).val = _
            rw [lexEquiv.apply_symm_apply]
          have h2lo : 2 ^ (bitWidth n - k) ≤ 2 * r := by rw [← hBk, pow_succ, mul_comm]; omega
          have h2hi : 2 * r + 1 < 2 ^ (bitWidth n - k + 1) := by
            have : 2 ^ (bitWidth n - k + 1) = 2 * 2 ^ (bitWidth n - (k + 1) + 1) := by
              rw [hBk, pow_succ, mul_comm]
            omega
          have hL := ih (by omega) (2 * r) h2lo (by omega)
          have hR := ih (by omega) (2 * r + 1) (by omega) h2hi
          have hmid1 : (2 * r) * 2 ^ k = r * 2 ^ (k + 1) := by rw [pow_succ]; ring
          have hmid2 : (2 * r + 1) * 2 ^ k = r * 2 ^ (k + 1) + 2 ^ k := by rw [pow_succ]; ring
          have hmid3 : (2 * r + 1 + 1) * 2 ^ k = (r + 1) * 2 ^ (k + 1) := by rw [pow_succ]; ring
          have hmid4 : (r + 1) * 2 ^ (k + 1) = r * 2 ^ (k + 1) + 2 ^ k + 2 ^ k := by
            rw [pow_succ]; ring
          have hgeB : 2 ^ bitWidth n ≤ r * 2 ^ (k + 1) := by
            calc 2 ^ bitWidth n = 2 ^ (bitWidth n - (k + 1)) * 2 ^ (k + 1) := by
                    rw [← pow_add, Nat.sub_add_cancel hk]
              _ ≤ r * 2 ^ (k + 1) := Nat.mul_le_mul_right _ hlo
          have hch0 : (qtCirc isAnd F n hn).child
              (qtHeapTag F, qtMkHeapTuple F hn v (lexEquiv.symm ⟨r, hr_lt⟩)) 0 =
              (qtHeapTag F, qtMkHeapTuple F hn v (lexEquiv.symm ⟨2 * r, by
                have : 2 ^ (bitWidth n - k + 1) ≤ 2 ^ (bitWidth n + 1) :=
                  Nat.pow_le_pow_right (by decide) (by omega)
                omega⟩)) := by
            simp [qtCirc, hn2, qtHeapTag, hr_rank, hr_int, qtMkHeapTuple_comp_toFree]
          have hch1 : (qtCirc isAnd F n hn).child
              (qtHeapTag F, qtMkHeapTuple F hn v (lexEquiv.symm ⟨r, hr_lt⟩)) 1 =
              (qtHeapTag F, qtMkHeapTuple F hn v (lexEquiv.symm ⟨2 * r + 1, by
                have : 2 ^ (bitWidth n - k + 1) ≤ 2 ^ (bitWidth n + 1) :=
                  Nat.pow_le_pow_right (by decide) (by omega)
                omega⟩)) := by
            simp [qtCirc, hn2, qtHeapTag, hr_rank, hr_int, qtMkHeapTuple_comp_toFree]
          cases isAnd with
          | true =>
              rw [(qtCirc true F n hn).evalGate_and x (by
                simp [qtCirc, hn2, qtHeapTag, hr_rank, hr_int])]
              simp only [hch0, hch1, Bool.and_eq_true]
              rw [hL, hR]
              simp only [↓reduceIte, hmid1, hmid2, hmid3]
              constructor
              · rintro ⟨h1, h2⟩ a ha1 ha2
                by_cases hsplit : a.val < r * 2 ^ (k + 1) + 2 ^ k - 2 ^ bitWidth n
                · exact h1 a ha1 hsplit
                · exact h2 a (by omega) ha2
              · intro hall
                exact ⟨fun a ha1 ha2 => hall a ha1 (by omega),
                  fun a ha1 ha2 => hall a (by omega) ha2⟩
          | false =>
              rw [(qtCirc false F n hn).evalGate_or x (by
                simp [qtCirc, hn2, qtHeapTag, hr_rank, hr_int])]
              simp only [hch0, hch1, Bool.or_eq_true]
              rw [hL, hR]
              simp only [Bool.false_eq_true, ↓reduceIte, hmid1, hmid2, hmid3]
              constructor
              · rintro (⟨a, ha1, ha2, hP⟩ | ⟨a, ha1, ha2, hP⟩)
                · exact ⟨a, ha1, by omega, hP⟩
                · exact ⟨a, by omega, ha2, hP⟩
              · rintro ⟨a, ha1, ha2, hP⟩
                by_cases hsplit : a.val < r * 2 ^ (k + 1) + 2 ^ k - 2 ^ bitWidth n
                · exact Or.inl ⟨a, ha1, hsplit, hP⟩
                · exact Or.inr ⟨a, by omega, ha2, hP⟩
    have hpf : padTuple (d := qtD F) hn v ∘ qtToFree F = v := funext fun i => by
      simp [padTuple_apply, qtToFree, i.isLt]
    have h1_lt : 1 < n ^ 3 := by rw [pow_three]; nlinarith
    have hch_root : ∀ p, (qtCirc isAnd F n hn).child (qtRootTag F, padTuple (d := qtD F) hn v) p =
        (qtHeapTag F, qtMkHeapTuple F hn v (lexEquiv.symm ⟨1, h1_lt⟩)) := fun _ => by
      simp [qtCirc, hn2, qtRootTag, hpf]
    rw [(qtCirc isAnd F n hn).evalGate_and x (by simp [qtCirc, hn2, qtRootTag])]
    simp only [hch_root, Bool.and_self]
    have hroot := hheap (bitWidth n) le_rfl 1 (by simp) (by simp)
    rw [hroot]
    have hleB : n ≤ 2 ^ bitWidth n := le_two_pow_bitWidth hn2
    have hsub1 : 1 * 2 ^ bitWidth n - 2 ^ bitWidth n = 0 := by simp
    have hsub2 : (1 + 1) * 2 ^ bitWidth n - 2 ^ bitWidth n = 2 ^ bitWidth n := by omega
    simp only [hn2, true_and, hsub1, hsub2]
    cases isAnd with
    | true =>
        simp only [↓reduceIte]
        exact ⟨fun h a => h a (Nat.zero_le _) (lt_of_lt_of_le a.isLt hleB),
          fun h a _ _ => h a⟩
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun ⟨a, _, _, hP⟩ => ⟨a, hP⟩,
          fun ⟨a, hP⟩ => ⟨a, Nat.zero_le _, lt_of_lt_of_le a.isLt hleB, hP⟩⟩
  · rw [(qtCirc isAnd F n hn).evalGate_const x (b := false) (by simp [qtCirc, hn2, qtRootTag])]
    simp [hn2]

/-- Balanced heap binary tree quantifier (`∀` if `isAnd`, `∃` otherwise) for `2 ≤ n` (outputting
`false` on `n = 1`). -/
private noncomputable def quantTreeGe2 (isAnd : Bool)
    (F : UniformBoolNC1MultiFamily (m + 1) P) :
    UniformBoolNC1MultiFamily m (fun n hn x v =>
      2 ≤ n ∧ if isAnd then (∀ a : Fin n, P n hn x (Fin.snoc v a))
              else (∃ a : Fin n, P n hn x (Fin.snoc v a))) :=
  { tags := F.tags + 2
    dim := qtD F
    dim_ge := le_trans (Nat.le_add_right m 3) (Nat.le_max_right _ _)
    outTag := qtRootTag F
    depthSlope := F.depthSlope + 1
    depthConst := F.depthConst + 3
    circuit := qtCirc isAnd F
    depth_le := fun n hn => by
      have hF := F.depth_le n hn
      have hB := bitWidth_le_log_add_one n
      dsimp only [qtCirc]
      split_ifs <;> (dsimp only; rw [Nat.add_mul, one_mul]; omega)
    kindFormula := qtKindFormula isAnd F
    kind_isFO := qt_kind_isFO isAnd F
    kind_spec := qt_kind_spec isAnd F
    inputFormula := qtInputFormula F
    input_isFO := fun t => by
      unfold qtInputFormula
      cases qtTagEquiv F t with
      | inl ab => cases ab with
        | inl s => exact FOMFormula.isFO_relabel _ _ (F.input_isFO s)
        | inr _ => exact FOMFormula.isFO_bot
      | inr _ => exact FOMFormula.isFO_bot
    input_spec := qt_input_spec isAnd F
    childFormula := qtChildFormula F
    child_isFO := qt_child_isFO F
    child_spec := qt_child_spec isAnd F
    computes := qt_computes isAnd F }

end QuantTreeGe2

/-- Balanced `O(log n)`-depth quantifier tree (`∀` if `isAnd`, `∃` otherwise). -/
noncomputable def quantTree {m : ℕ} (isAnd : Bool)
    {P : ∀ n, 0 < n → (Fin n → Bool) → (Fin (m + 1) → Fin n) → Prop}
    (F : UniformBoolNC1MultiFamily (m + 1) P) :
    UniformBoolNC1MultiFamily m (fun n hn x v =>
      if isAnd then (∀ a : Fin n, P n hn x (Fin.snoc v a))
      else (∃ a : Fin n, P n hn x (Fin.snoc v a))) :=
  let F1 := F.evalAtZeroTuple (k := 1)
  let F2 := quantTreeGe2 isAnd F
  let G := iteSingleton F1 F2
  { G with
    computes := fun n hn x v => (G.computes n hn x v).trans (by
      by_cases hn1 : n = 1
      · simp only [hn1, ↓reduceIte]
        have hsnoc : Fin.append v (fun _ : Fin 1 => (⟨0, hn⟩ : Fin n)) =
            Fin.snoc v ⟨0, hn⟩ := by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · have : Fin.last m = Fin.natAdd m (0 : Fin 1) := Fin.ext rfl
            rw [this, Fin.append_right, ← this, Fin.snoc_last]
          · have : j.castSucc = Fin.castAdd 1 j := Fin.ext rfl
            rw [this, Fin.append_left, ← this, Fin.snoc_castSucc]
        rw [hsnoc]
        have huniq : ∀ a : Fin n, a = ⟨0, hn⟩ := fun a => Fin.ext (by have := a.isLt; omega)
        cases isAnd with
        | true =>
            simp only [↓reduceIte]
            exact ⟨fun h a => by rwa [huniq a], fun h => h ⟨0, hn⟩⟩
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨fun h => ⟨⟨0, hn⟩, h⟩, fun ⟨a, ha⟩ => by rwa [huniq a] at ha⟩
      · have hn2 : 2 ≤ n := by omega
        simp [hn1, hn2]) }

/-- Existential quantification in DLOGTIME-uniform `NC¹` (`+ Nat.log 2 n + 4` depth). -/
noncomputable def ex {m : ℕ}
    {P : ∀ n, 0 < n → (Fin n → Bool) → (Fin (m + 1) → Fin n) → Prop}
    (F : UniformBoolNC1MultiFamily (m + 1) P) :
    UniformBoolNC1MultiFamily m (fun n hn x v => ∃ a : Fin n, P n hn x (Fin.snoc v a)) :=
  let G := F.quantTree false
  { G with computes := fun n hn x v => (G.computes n hn x v).trans (by simp) }

/-- Universal quantification in DLOGTIME-uniform `NC¹` (`+ Nat.log 2 n + 4` depth). -/
noncomputable def all {m : ℕ}
    {P : ∀ n, 0 < n → (Fin n → Bool) → (Fin (m + 1) → Fin n) → Prop}
    (F : UniformBoolNC1MultiFamily (m + 1) P) :
    UniformBoolNC1MultiFamily m (fun n hn x v => ∀ a : Fin n, P n hn x (Fin.snoc v a)) :=
  let G := F.quantTree true
  { G with computes := fun n hn x v => (G.computes n hn x v).trans (by simp) }

end UniformBoolNC1MultiFamily

end Papers.arxiv_1704_08705
