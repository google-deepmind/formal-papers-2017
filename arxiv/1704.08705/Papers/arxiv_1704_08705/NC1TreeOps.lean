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

public import Papers.arxiv_1704_08705.UniformNC1
public import Papers.arxiv_1704_08705.TupleBitFO

/-!
# DLOGTIME-Uniform `NC¹` Tree Quantifiers and Ripple Threshold Comparator

Builds key logarithmic-depth fan-in-2 Boolean circuit combinators over `UniformBoolNC1MultiFamily`:
- `isSingletonFOM` and `UniformBoolNC1MultiFamily.iteSingleton` for splitting `n = 1` vs. `n ≥ 2`,
- `UniformBoolNC1MultiFamily.evalAtZeroTuple` for fixing trailing parameters to `0`,
- `UniformBoolNC1MultiFamily.quantTree`, `ex`, and `all` via balanced heap trees of depth
  `O(log n)`, and
- `UniformBoolNC1MultiFamily.rippleGeThreshold`, a `W`-bit ripple comparator testing `val ≥ T`
  against any FO-definable threshold `T < 2 ^ W` in depth `O(W)`.
-/

public section

namespace Papers.arxiv_1704_08705

open Cslib.Logic.FO.Ordered (lexEquiv lexRank)

/-! ### Singleton domain predicate and bit-width cube bound -/

/-- Pure `IsFO` sentence over `emptyLanguage` holding iff the domain size is `n = 1`. -/
noncomputable def isSingletonFOM : FOMFormula emptyLanguage (Fin 0) :=
  FOMFormula.all (FOMFormula.isZero none)

theorem isFO_isSingletonFOM : FOMFormula.IsFO isSingletonFOM :=
  FOMFormula.isFO_isZero _

theorem realize_isSingletonFOM {n : ℕ} (hn : 0 < n) (v : Fin 0 → Fin n) :
    isSingletonFOM.Realize v ↔ n = 1 := by
  simp only [isSingletonFOM, FOMFormula.realize_all, FOMFormula.realize_isZero, Option.elim_none]
  constructor
  · intro h
    by_contra hne
    have h2 : 1 < n := by omega
    have := h ⟨1, h2⟩
    simp at this
  · intro h1 a
    have := a.isLt
    omega

/-- Pure `IsFO` sentence holding iff `2 ≤ n`. -/
noncomputable def isGeTwoFOM : FOMFormula emptyLanguage (Fin 0) :=
  FOMFormula.not isSingletonFOM

theorem isFO_isGeTwoFOM : FOMFormula.IsFO isGeTwoFOM := isFO_isSingletonFOM

theorem realize_isGeTwoFOM {n : ℕ} (hn : 0 < n) (v : Fin 0 → Fin n) :
    isGeTwoFOM.Realize v ↔ 2 ≤ n := by
  simp only [isGeTwoFOM, FOMFormula.realize_not, realize_isSingletonFOM hn]
  omega

/-- For `n ≥ 2`, a balanced binary heap over `n` leaves fits in `n ^ 3` indices. -/
theorem two_pow_bitWidth_succ_lt_cube {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (bitWidth n + 1) < n ^ 3 := by
  by_cases h2 : n = 2
  · subst h2; decide
  · have h3 : 3 ≤ n := by omega
    have hlt := two_pow_bitWidth_lt hn
    have hpow : 2 ^ (bitWidth n + 1) = 2 * 2 ^ bitWidth n := by rw [pow_succ, mul_comm]
    have hcube : 4 * n < n ^ 3 := by rw [pow_three]; nlinarith
    omega

/-- Natural-number value of the lowest `r` bits of a Boolean stream `f : ℕ → Bool`. -/
@[expose] def bitStreamVal (f : ℕ → Bool) (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, if f i then 2 ^ i else 0

theorem bitStreamVal_zero (f : ℕ → Bool) : bitStreamVal f 0 = 0 := by
  simp [bitStreamVal]

theorem bitStreamVal_succ (f : ℕ → Bool) (r : ℕ) :
    bitStreamVal f (r + 1) = bitStreamVal f r + if f r then 2 ^ r else 0 := by
  simp [bitStreamVal, Finset.sum_range_succ]

theorem bitStreamVal_lt_two_pow (f : ℕ → Bool) (r : ℕ) : bitStreamVal f r < 2 ^ r := by
  induction r with
  | zero => simp [bitStreamVal]
  | succ r ih =>
      rw [bitStreamVal_succ, pow_succ]
      cases f r <;> simp <;> omega

theorem mod_two_pow_succ (t r : ℕ) :
    t % 2 ^ (r + 1) = t % 2 ^ r + if t.testBit r then 2 ^ r else 0 := by
  have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := by rw [pow_succ]
  have hq : t % (2 ^ r * 2) = t % 2 ^ r + 2 ^ r * ((t / 2 ^ r) % 2) := by
    rw [Nat.mod_mul, mul_comm (2 ^ r)]
  rw [hpow, hq, Nat.testBit_eq_decide_div_mod_eq]
  have hmod2 : (t / 2 ^ r) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h1 : (t / 2 ^ r) % 2 = 1
  · simp [h1]
  · have h0 : (t / 2 ^ r) % 2 = 0 := by omega
    simp [h0]

namespace UniformBoolNC1MultiFamily

/-! ### Fixing trailing parameters to `0` and switching on `n = 1` vs. `n ≥ 2` -/

/-- Specialize the last `k` free parameters of `F` to `0` without adding gates or depth. -/
noncomputable def evalAtZeroTuple {m k : ℕ}
    {P : ∀ n, 0 < n → (Fin n → Bool) → (Fin (m + k) → Fin n) → Prop}
    (F : UniformBoolNC1MultiFamily (m + k) P) :
    UniformBoolNC1MultiFamily m (fun n hn x v =>
      P n hn x (Fin.append v fun _ => ⟨0, hn⟩)) where
  tags := F.tags
  dim := F.dim
  dim_ge := le_trans (Nat.le_add_right m k) F.dim_ge
  outTag := F.outTag
  depthSlope := F.depthSlope
  depthConst := F.depthConst
  circuit := F.circuit
  depth_le := F.depth_le
  kindFormula := F.kindFormula
  kind_isFO := F.kind_isFO
  kind_spec := F.kind_spec
  inputFormula := F.inputFormula
  input_isFO := F.input_isFO
  input_spec := F.input_spec
  childFormula := F.childFormula
  child_isFO := F.child_isFO
  child_spec := F.child_spec
  computes n hn x v := by
    have hp : padTuple (d := F.dim) hn v =
        padTuple (d := F.dim) hn (Fin.append v fun _ : Fin k => ⟨0, hn⟩) := by
      funext i
      by_cases hi : i.val < m
      · have hi2 : i.val < m + k := by omega
        simp only [padTuple_apply, hi, hi2, ↓reduceDIte]
        have hidx : (⟨i.val, hi2⟩ : Fin (m + k)) = Fin.castAdd k ⟨i.val, hi⟩ := Fin.ext rfl
        rw [hidx, Fin.append_left]
      · simp only [padTuple_apply, hi, ↓reduceDIte]
        by_cases hi2 : i.val < m + k
        · simp only [hi2, ↓reduceDIte]
          have hidx : (⟨i.val, hi2⟩ : Fin (m + k)) =
              Fin.natAdd m ⟨i.val - m, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx, Fin.append_right]
        · simp [hi2]
    rw [hp]
    exact F.computes n hn x _

/-- Combine `F₁` (used when `n = 1`) and `F₂` (used when `2 ≤ n`) into a single uniform `NC¹`
circuit family. -/
noncomputable def iteSingleton {m : ℕ}
    {P₁ P₂ : ∀ n, 0 < n → (Fin n → Bool) → (Fin m → Fin n) → Prop}
    (F₁ : UniformBoolNC1MultiFamily m P₁) (F₂ : UniformBoolNC1MultiFamily m P₂) :
    UniformBoolNC1MultiFamily m (fun n hn x v => if n = 1 then P₁ n hn x v else P₂ n hn x v) := by
  let D := max F₁.dim F₂.dim
  have hDm : m ≤ D := le_trans F₁.dim_ge (Nat.le_max_left _ _)
  let toF₁ : Fin F₁.dim → Fin D := fun i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_left _ _)⟩
  let toF₂ : Fin F₂.dim → Fin D := fun i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_right _ _)⟩
  let tagEquiv : Fin (F₁.tags + F₂.tags + 1) ≃ (Fin F₁.tags ⊕ Fin F₂.tags) ⊕ Unit :=
    (finSuccEquivLast.trans (Equiv.optionEquivSumPUnit _)).trans
      (finSumFinEquiv.symm.sumCongr (Equiv.refl Unit))
  let mkCirc : ∀ n, 0 < n → BoolNC1Circuit (Fin (F₁.tags + F₂.tags + 1) × (Fin D → Fin n)) n :=
    fun n hn =>
      let dM := max (F₁.circuit n hn).depth (F₂.circuit n hn).depth
      { depth := dM + 1
        level := fun g => match tagEquiv g.1 with
          | .inl (.inl s) =>
              ⟨((F₁.circuit n hn).level (s, g.2 ∘ toF₁)).val, by
                have := ((F₁.circuit n hn).level (s, g.2 ∘ toF₁)).isLt; omega⟩
          | .inl (.inr s) =>
              ⟨((F₂.circuit n hn).level (s, g.2 ∘ toF₂)).val, by
                have := ((F₂.circuit n hn).level (s, g.2 ∘ toF₂)).isLt; omega⟩
          | .inr () => Fin.last (dM + 1)
        kind := fun g => match tagEquiv g.1 with
          | .inl (.inl s) => (F₁.circuit n hn).kind (s, g.2 ∘ toF₁)
          | .inl (.inr s) => (F₂.circuit n hn).kind (s, g.2 ∘ toF₂)
          | .inr () => .and
        inputPos := fun g => match tagEquiv g.1 with
          | .inl (.inl s) => (F₁.circuit n hn).inputPos (s, g.2 ∘ toF₁)
          | .inl (.inr s) => (F₂.circuit n hn).inputPos (s, g.2 ∘ toF₂)
          | .inr () => ⟨0, hn⟩
        child := fun g p => match tagEquiv g.1 with
          | .inl (.inl s) =>
              let ch := (F₁.circuit n hn).child (s, g.2 ∘ toF₁) p
              (tagEquiv.symm (.inl (.inl ch.1)), padTuple (d := D) hn ch.2)
          | .inl (.inr s) =>
              let ch := (F₂.circuit n hn).child (s, g.2 ∘ toF₂) p
              (tagEquiv.symm (.inl (.inr ch.1)), padTuple (d := D) hn ch.2)
          | .inr () =>
              if n = 1 then (tagEquiv.symm (.inl (.inl F₁.outTag)), g.2)
              else (tagEquiv.symm (.inl (.inr F₂.outTag)), g.2)
        level_lt_left := fun g hg => by
          cases ht : tagEquiv g.1 with
          | inl ab =>
              cases ab with
              | inl s =>
                  simp only [ht] at hg ⊢
                  rw [Fin.lt_def]; dsimp only
                  have hlt := (F₁.circuit n hn).level_lt_left (s, g.2 ∘ toF₁) hg
                  have hpad : padTuple (d := D) hn ((F₁.circuit n hn).child (s, g.2 ∘ toF₁) 0).2 ∘
                      toF₁ = ((F₁.circuit n hn).child (s, g.2 ∘ toF₁) 0).2 :=
                    funext fun i => by simp [padTuple_apply, toF₁, i.isLt]
                  simp only [Equiv.apply_symm_apply, hpad]
                  exact hlt
              | inr s =>
                  simp only [ht] at hg ⊢
                  rw [Fin.lt_def]; dsimp only
                  have hlt := (F₂.circuit n hn).level_lt_left (s, g.2 ∘ toF₂) hg
                  have hpad : padTuple (d := D) hn ((F₂.circuit n hn).child (s, g.2 ∘ toF₂) 0).2 ∘
                      toF₂ = ((F₂.circuit n hn).child (s, g.2 ∘ toF₂) 0).2 :=
                    funext fun i => by simp [padTuple_apply, toF₂, i.isLt]
                  simp only [Equiv.apply_symm_apply, hpad]
                  exact hlt
          | inr _ =>
              split_ifs
              · rw [Fin.lt_def]; dsimp only; simp only [Equiv.apply_symm_apply, Fin.val_last]
                have := ((F₁.circuit n hn).level (F₁.outTag, g.2 ∘ toF₁)).isLt; omega
              · rw [Fin.lt_def]; dsimp only; simp only [Equiv.apply_symm_apply, Fin.val_last]
                have := ((F₂.circuit n hn).level (F₂.outTag, g.2 ∘ toF₂)).isLt; omega
        level_lt_right := fun g hg => by
          cases ht : tagEquiv g.1 with
          | inl ab =>
              cases ab with
              | inl s =>
                  simp only [ht] at hg ⊢
                  rw [Fin.lt_def]; dsimp only
                  have hlt := (F₁.circuit n hn).level_lt_right (s, g.2 ∘ toF₁) hg
                  have hpad : padTuple (d := D) hn ((F₁.circuit n hn).child (s, g.2 ∘ toF₁) 1).2 ∘
                      toF₁ = ((F₁.circuit n hn).child (s, g.2 ∘ toF₁) 1).2 :=
                    funext fun i => by simp [padTuple_apply, toF₁, i.isLt]
                  simp only [Equiv.apply_symm_apply, hpad]
                  exact hlt
              | inr s =>
                  simp only [ht] at hg ⊢
                  rw [Fin.lt_def]; dsimp only
                  have hlt := (F₂.circuit n hn).level_lt_right (s, g.2 ∘ toF₂) hg
                  have hpad : padTuple (d := D) hn ((F₂.circuit n hn).child (s, g.2 ∘ toF₂) 1).2 ∘
                      toF₂ = ((F₂.circuit n hn).child (s, g.2 ∘ toF₂) 1).2 :=
                    funext fun i => by simp [padTuple_apply, toF₂, i.isLt]
                  simp only [Equiv.apply_symm_apply, hpad]
                  exact hlt
          | inr _ =>
              split_ifs
              · rw [Fin.lt_def]; dsimp only; simp only [Equiv.apply_symm_apply, Fin.val_last]
                have := ((F₁.circuit n hn).level (F₁.outTag, g.2 ∘ toF₁)).isLt; omega
              · rw [Fin.lt_def]; dsimp only; simp only [Equiv.apply_symm_apply, Fin.val_last]
                have := ((F₂.circuit n hn).level (F₂.outTag, g.2 ∘ toF₂)).isLt; omega }
  refine
    { tags := F₁.tags + F₂.tags + 1
      dim := D
      dim_ge := hDm
      outTag := tagEquiv.symm (.inr ())
      depthSlope := max F₁.depthSlope F₂.depthSlope
      depthConst := max F₁.depthConst F₂.depthConst + 1
      circuit := mkCirc
      depth_le := fun n hn => by
        dsimp only [mkCirc]
        have h1 := F₁.depth_le n hn
        have h2 := F₂.depth_le n hn
        have hs1 : F₁.depthSlope * Nat.log 2 n ≤ max F₁.depthSlope F₂.depthSlope * Nat.log 2 n :=
          Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
        have hs2 : F₂.depthSlope * Nat.log 2 n ≤ max F₁.depthSlope F₂.depthSlope * Nat.log 2 n :=
          Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
        omega
      kindFormula := fun t k => match tagEquiv t with
        | .inl (.inl s) => (F₁.kindFormula s k).relabel toF₁
        | .inl (.inr s) => (F₂.kindFormula s k).relabel toF₂
        | .inr () => if k = .and then .top else .bot
      kind_isFO := fun t k => by
        cases tagEquiv t with
        | inl ab => cases ab with
          | inl s => exact FOMFormula.isFO_relabel _ _ (F₁.kind_isFO s k)
          | inr s => exact FOMFormula.isFO_relabel _ _ (F₂.kind_isFO s k)
        | inr _ => split_ifs <;> simp
      kind_spec := fun n hn t k u => by
        simp only [mkCirc]
        cases h : tagEquiv t with
        | inl ab => cases ab with
          | inl s => simpa [FOMFormula.realize_relabel] using F₁.kind_spec n hn s k (u ∘ toF₁)
          | inr s => simpa [FOMFormula.realize_relabel] using F₂.kind_spec n hn s k (u ∘ toF₂)
        | inr _ => cases k <;> simp
      inputFormula := fun t => match tagEquiv t with
        | .inl (.inl s) => (F₁.inputFormula s).relabel (Sum.map toF₁ id)
        | .inl (.inr s) => (F₂.inputFormula s).relabel (Sum.map toF₂ id)
        | .inr () => .bot
      input_isFO := fun t => by
        cases tagEquiv t with
        | inl ab => cases ab with
          | inl s => exact FOMFormula.isFO_relabel _ _ (F₁.input_isFO s)
          | inr s => exact FOMFormula.isFO_relabel _ _ (F₂.input_isFO s)
        | inr _ => exact FOMFormula.isFO_bot
      input_spec := fun n hn t u i hk => by
        simp only [mkCirc] at hk ⊢
        cases h : tagEquiv t with
        | inl ab => cases ab with
          | inl s =>
              simp only [h] at hk ⊢
              rw [FOMFormula.realize_relabel]
              have hc : (Sum.elim u (fun _ : Fin 1 => i) ∘ Sum.map toF₁ id) =
                  Sum.elim (u ∘ toF₁) (fun _ => i) := by funext z; cases z <;> rfl
              rw [hc]; exact F₁.input_spec n hn s (u ∘ toF₁) i hk
          | inr s =>
              simp only [h] at hk ⊢
              rw [FOMFormula.realize_relabel]
              have hc : (Sum.elim u (fun _ : Fin 1 => i) ∘ Sum.map toF₂ id) =
                  Sum.elim (u ∘ toF₂) (fun _ => i) := by funext z; cases z <;> rfl
              rw [hc]; exact F₂.input_spec n hn s (u ∘ toF₂) i hk
        | inr _ => simp [h] at hk
      childFormula := fun t₁ t₂ p => match tagEquiv t₁, tagEquiv t₂ with
        | .inl (.inl s₁), .inl (.inl s₂) =>
            FOMFormula.and ((F₁.childFormula s₁ s₂ p).relabel (Sum.map toF₁ toF₁))
              ((isZeroTailFOM F₁.dim D).relabel Sum.inr)
        | .inl (.inr s₁), .inl (.inr s₂) =>
            FOMFormula.and ((F₂.childFormula s₁ s₂ p).relabel (Sum.map toF₂ toF₂))
              ((isZeroTailFOM F₂.dim D).relabel Sum.inr)
        | .inr (), .inl (.inl s₂) =>
            if s₂ = F₁.outTag then
              FOMFormula.and (isSingletonFOM.relabel Fin.elim0)
                (FOMFormula.iAnd fun i : Fin D => FOMFormula.eq (.inl i) (.inr i))
            else .bot
        | .inr (), .inl (.inr s₂) =>
            if s₂ = F₂.outTag then
              FOMFormula.and (isGeTwoFOM.relabel Fin.elim0)
                (FOMFormula.iAnd fun i : Fin D => FOMFormula.eq (.inl i) (.inr i))
            else .bot
        | _, _ => .bot
      child_isFO := fun t₁ t₂ p => by
        cases tagEquiv t₁ with
        | inl ab₁ => cases ab₁ with
          | inl s₁ => cases tagEquiv t₂ with
            | inl ab₂ => cases ab₂ with
              | inl s₂ =>
                  exact ⟨FOMFormula.isFO_relabel _ _ (F₁.child_isFO s₁ s₂ p),
                    FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM _ _)⟩
              | inr _ => exact FOMFormula.isFO_bot
            | inr _ => exact FOMFormula.isFO_bot
          | inr s₁ => cases tagEquiv t₂ with
            | inl ab₂ => cases ab₂ with
              | inl _ => exact FOMFormula.isFO_bot
              | inr s₂ =>
                  exact ⟨FOMFormula.isFO_relabel _ _ (F₂.child_isFO s₁ s₂ p),
                    FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM _ _)⟩
            | inr _ => exact FOMFormula.isFO_bot
        | inr u => cases u; cases tagEquiv t₂ with
          | inl ab₂ => cases ab₂ with
            | inl s₂ =>
                dsimp only; split_ifs
                · exact ⟨FOMFormula.isFO_relabel _ _ isFO_isSingletonFOM,
                    FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _⟩
                · exact FOMFormula.isFO_bot
            | inr s₂ =>
                dsimp only; split_ifs
                · exact ⟨FOMFormula.isFO_relabel _ _ isFO_isGeTwoFOM,
                    FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _⟩
                · exact FOMFormula.isFO_bot
          | inr _ => exact FOMFormula.isFO_bot
      child_spec := fun n hn t₁ t₂ p u₁ u₂ => by
        simp only [mkCirc]
        cases h1 : tagEquiv t₁ with
        | inl ab₁ => cases ab₁ with
          | inl s₁ => cases h2 : tagEquiv t₂ with
            | inl ab₂ => cases ab₂ with
              | inl s₂ =>
                  simp only [Prod.mk.injEq, FOMFormula.realize_and, FOMFormula.realize_relabel]
                  have hc : (Sum.elim u₁ u₂ ∘ Sum.map toF₁ toF₁) =
                      Sum.elim (u₁ ∘ toF₁) (u₂ ∘ toF₁) := by funext z; cases z <;> rfl
                  rw [hc, realize_isZeroTailFOM,
                    ← F₁.child_spec n hn s₁ s₂ p (u₁ ∘ toF₁) (u₂ ∘ toF₁)]
                  constructor
                  · rintro ⟨ht, hu⟩
                    have hs : ((F₁.circuit n hn).child (s₁, u₁ ∘ toF₁) p).1 = s₂ := by
                      have := congrArg tagEquiv ht
                      simp only [Equiv.apply_symm_apply, h2] at this
                      injection this with h'; injection h'
                    refine ⟨Prod.ext hs (funext fun i => ?_), fun i hi => by
                      rw [← hu]; simp [padTuple_apply, Nat.not_lt.mpr hi]⟩
                    have hci := congrFun hu (toF₁ i)
                    simp only [padTuple_apply, toF₁, i.isLt, ↓reduceDIte] at hci
                    exact hci
                  · rintro ⟨hch, hzero⟩
                    refine ⟨tagEquiv.injective (by simp [(Prod.mk.inj hch).1, h2]),
                      funext fun i => ?_⟩
                    by_cases hi : i.val < F₁.dim
                    · rw [(Prod.mk.inj hch).2, padTuple_apply_lt hn _ hi]; rfl
                    · rw [padTuple_apply_ge hn _ (Nat.le_of_not_lt hi)]
                      exact Fin.ext (hzero i (Nat.le_of_not_lt hi)).symm
              | inr _ =>
                  simp only [Prod.mk.injEq, FOMFormula.realize_bot, iff_false, not_and]
                  intro ht _; have := congrArg tagEquiv ht; simp [h2] at this
            | inr _ =>
                simp only [Prod.mk.injEq, FOMFormula.realize_bot, iff_false, not_and]
                intro ht _; have := congrArg tagEquiv ht; simp [h2] at this
          | inr s₁ => cases h2 : tagEquiv t₂ with
            | inl ab₂ => cases ab₂ with
              | inl _ =>
                  simp only [Prod.mk.injEq, FOMFormula.realize_bot, iff_false, not_and]
                  intro ht _; have := congrArg tagEquiv ht; simp [h2] at this
              | inr s₂ =>
                  simp only [Prod.mk.injEq, FOMFormula.realize_and, FOMFormula.realize_relabel]
                  have hc : (Sum.elim u₁ u₂ ∘ Sum.map toF₂ toF₂) =
                      Sum.elim (u₁ ∘ toF₂) (u₂ ∘ toF₂) := by funext z; cases z <;> rfl
                  rw [hc, realize_isZeroTailFOM,
                    ← F₂.child_spec n hn s₁ s₂ p (u₁ ∘ toF₂) (u₂ ∘ toF₂)]
                  constructor
                  · rintro ⟨ht, hu⟩
                    have hs : ((F₂.circuit n hn).child (s₁, u₁ ∘ toF₂) p).1 = s₂ := by
                      have := congrArg tagEquiv ht
                      simp only [Equiv.apply_symm_apply, h2] at this
                      injection this with h'; injection h'
                    refine ⟨Prod.ext hs (funext fun i => ?_), fun i hi => by
                      rw [← hu]; simp [padTuple_apply, Nat.not_lt.mpr hi]⟩
                    have hci := congrFun hu (toF₂ i)
                    simp only [padTuple_apply, toF₂, i.isLt, ↓reduceDIte] at hci
                    exact hci
                  · rintro ⟨hch, hzero⟩
                    refine ⟨tagEquiv.injective (by simp [(Prod.mk.inj hch).1, h2]),
                      funext fun i => ?_⟩
                    by_cases hi : i.val < F₂.dim
                    · rw [(Prod.mk.inj hch).2, padTuple_apply_lt hn _ hi]; rfl
                    · rw [padTuple_apply_ge hn _ (Nat.le_of_not_lt hi)]
                      exact Fin.ext (hzero i (Nat.le_of_not_lt hi)).symm
            | inr _ =>
                simp only [Prod.mk.injEq, FOMFormula.realize_bot, iff_false, not_and]
                intro ht _; have := congrArg tagEquiv ht; simp [h2] at this
        | inr _ => cases h2 : tagEquiv t₂ with
          | inl ab₂ => cases ab₂ with
            | inl s₂ =>
                by_cases hn1 : n = 1
                · simp only [hn1, ↓reduceIte, Prod.mk.injEq]
                  by_cases hs : s₂ = F₁.outTag
                  · subst hs
                    simp only [↓reduceIte, FOMFormula.realize_and, FOMFormula.realize_relabel,
                      realize_isSingletonFOM hn, FOMFormula.realize_iAnd, FOMFormula.realize_eq,
                      Sum.elim_inl, Sum.elim_inr, hn1, true_and]
                    constructor
                    · rintro ⟨_, hu⟩ i; exact congrFun hu i
                    · intro hu; exact ⟨tagEquiv.injective (by simp [h2]), funext hu⟩
                  · simp only [hs, ↓reduceIte, FOMFormula.realize_bot, iff_false, not_and]
                    intro ht _; have := congrArg tagEquiv ht; simp [h2] at this; exact hs this.symm
                · simp only [hn1, ↓reduceIte, Prod.mk.injEq]
                  by_cases hs : s₂ = F₁.outTag
                  · simp only [hs, ↓reduceIte, FOMFormula.realize_and, FOMFormula.realize_relabel,
                      realize_isSingletonFOM hn, hn1, false_and, iff_false, not_and]
                    intro ht _; have := congrArg tagEquiv ht; simp [h2] at this
                  · simp only [hs, ↓reduceIte, FOMFormula.realize_bot, iff_false, not_and]
                    intro ht _; have := congrArg tagEquiv ht; simp [h2] at this
            | inr s₂ =>
                by_cases hn1 : n = 1
                · simp only [hn1, ↓reduceIte, Prod.mk.injEq]
                  by_cases hs : s₂ = F₂.outTag
                  · simp only [hs, ↓reduceIte, FOMFormula.realize_and, FOMFormula.realize_relabel,
                      realize_isGeTwoFOM hn, show ¬ 2 ≤ n by omega, false_and, iff_false, not_and]
                    intro ht _; have := congrArg tagEquiv ht; simp [h2] at this
                  · simp only [hs, ↓reduceIte, FOMFormula.realize_bot, iff_false, not_and]
                    intro ht _; have := congrArg tagEquiv ht; simp [h2] at this
                · have hge2 : 2 ≤ n := by omega
                  simp only [hn1, ↓reduceIte, Prod.mk.injEq]
                  by_cases hs : s₂ = F₂.outTag
                  · subst hs
                    simp only [↓reduceIte, FOMFormula.realize_and, FOMFormula.realize_relabel,
                      realize_isGeTwoFOM hn, FOMFormula.realize_iAnd, FOMFormula.realize_eq,
                      Sum.elim_inl, Sum.elim_inr, hge2, true_and]
                    constructor
                    · rintro ⟨_, hu⟩ i; exact congrFun hu i
                    · intro hu; exact ⟨tagEquiv.injective (by simp [h2]), funext hu⟩
                  · simp only [hs, ↓reduceIte, FOMFormula.realize_bot, iff_false, not_and]
                    intro ht _; have := congrArg tagEquiv ht; simp [h2] at this; exact hs this.symm
          | inr _ =>
              simp only [FOMFormula.realize_bot, iff_false]
              split_ifs <;> (intro h; have := congrArg (fun g => tagEquiv g.1) h; simp [h2] at this)
      computes := fun n hn x v => ?_ }
  have hF₁ : ∀ (s : Fin F₁.tags) (u : Fin D → Fin n),
      (mkCirc n hn).evalGate x (tagEquiv.symm (.inl (.inl s)), u) =
        (F₁.circuit n hn).evalGate x (s, u ∘ toF₁) := by
    let S : Fin (F₁.tags + F₂.tags + 1) × (Fin D → Fin n) → Prop :=
      fun g => ∃ s, tagEquiv g.1 = .inl (.inl s)
    let proj : ∀ g, S g → Fin F₁.tags × (Fin F₁.dim → Fin n) := fun g hg => (hg.choose, g.2 ∘ toF₁)
    have hpt : ∀ g (hg : S g), tagEquiv g.1 = .inl (.inl (proj g hg).1) :=
      fun _ hg => hg.choose_spec
    let emb : Fin F₁.tags × (Fin F₁.dim → Fin n) →
        Fin (F₁.tags + F₂.tags + 1) × (Fin D → Fin n) :=
      fun h => (tagEquiv.symm (.inl (.inl h.1)), padTuple (d := D) hn h.2)
    have hemb : ∀ h, S (emb h) := fun h => ⟨h.1, by simp [emb]⟩
    have hpe : ∀ h, proj (emb h) (hemb h) = h := fun h => Prod.ext (by
      have := hpt (emb h) (hemb h); simp only [emb, Equiv.apply_symm_apply] at this
      injection this with h'; injection h' with h''; exact h''.symm)
      (funext fun i => by simp [proj, emb, padTuple_apply, toF₁, i.isLt])
    have hsim := BoolNC1Circuit.evalGate_eq_of_embed (F₁.circuit n hn) (mkCirc n hn) x S proj emb
      hemb hpe
      (fun g hg => by simp only [mkCirc, hpt g hg]; rfl)
      (fun g hg => by simp only [mkCirc, hpt g hg]; rfl)
      (fun g hg => by simp only [mkCirc, hpt g hg]; rfl)
      (fun g hg _ => by simp only [mkCirc, hpt g hg, emb]; rfl)
      (fun g hg _ => by simp only [mkCirc, hpt g hg, emb]; rfl)
    intro s u
    have hS : S (tagEquiv.symm (.inl (.inl s)), u) := ⟨s, by simp⟩
    have h1 := hsim _ hS
    have hpr : proj _ hS = (s, u ∘ toF₁) := Prod.ext (by
      have h2 := hpt _ hS; simp only [Equiv.apply_symm_apply] at h2
      injection h2 with h2'; injection h2' with h2''; exact h2''.symm) rfl
    rwa [hpr] at h1
  have hF₂ : ∀ (s : Fin F₂.tags) (u : Fin D → Fin n),
      (mkCirc n hn).evalGate x (tagEquiv.symm (.inl (.inr s)), u) =
        (F₂.circuit n hn).evalGate x (s, u ∘ toF₂) := by
    let S : Fin (F₁.tags + F₂.tags + 1) × (Fin D → Fin n) → Prop :=
      fun g => ∃ s, tagEquiv g.1 = .inl (.inr s)
    let proj : ∀ g, S g → Fin F₂.tags × (Fin F₂.dim → Fin n) := fun g hg => (hg.choose, g.2 ∘ toF₂)
    have hpt : ∀ g (hg : S g), tagEquiv g.1 = .inl (.inr (proj g hg).1) :=
      fun _ hg => hg.choose_spec
    let emb : Fin F₂.tags × (Fin F₂.dim → Fin n) →
        Fin (F₁.tags + F₂.tags + 1) × (Fin D → Fin n) :=
      fun h => (tagEquiv.symm (.inl (.inr h.1)), padTuple (d := D) hn h.2)
    have hemb : ∀ h, S (emb h) := fun h => ⟨h.1, by simp [emb]⟩
    have hpe : ∀ h, proj (emb h) (hemb h) = h := fun h => Prod.ext (by
      have := hpt (emb h) (hemb h); simp only [emb, Equiv.apply_symm_apply] at this
      injection this with h'; injection h' with h''; exact h''.symm)
      (funext fun i => by simp [proj, emb, padTuple_apply, toF₂, i.isLt])
    have hsim := BoolNC1Circuit.evalGate_eq_of_embed (F₂.circuit n hn) (mkCirc n hn) x S proj emb
      hemb hpe
      (fun g hg => by simp only [mkCirc, hpt g hg]; rfl)
      (fun g hg => by simp only [mkCirc, hpt g hg]; rfl)
      (fun g hg => by simp only [mkCirc, hpt g hg]; rfl)
      (fun g hg _ => by simp only [mkCirc, hpt g hg, emb]; rfl)
      (fun g hg _ => by simp only [mkCirc, hpt g hg, emb]; rfl)
    intro s u
    have hS : S (tagEquiv.symm (.inl (.inr s)), u) := ⟨s, by simp⟩
    have h1 := hsim _ hS
    have hpr : proj _ hS = (s, u ∘ toF₂) := Prod.ext (by
      have h2 := hpt _ hS; simp only [Equiv.apply_symm_apply] at h2
      injection h2 with h2'; injection h2' with h2''; exact h2''.symm) rfl
    rwa [hpr] at h1
  rw [(mkCirc n hn).evalGate_and x (by simp [mkCirc])]
  by_cases hn1 : n = 1
  · have hch : ∀ p, (mkCirc n hn).child (tagEquiv.symm (.inr ()), padTuple (d := D) hn v) p =
        (tagEquiv.symm (.inl (.inl F₁.outTag)), padTuple (d := D) hn v) :=
      fun _ => by simp [mkCirc, hn1]
    have hp : padTuple (d := D) hn v ∘ toF₁ = padTuple (d := F₁.dim) hn v :=
      padTuple_proj_eq hn (Nat.le_max_left _ _) v
    simp only [hch, hn1, ↓reduceIte, Bool.and_self]
    rw [hF₁, hp, F₁.computes]
  · have hch : ∀ p, (mkCirc n hn).child (tagEquiv.symm (.inr ()), padTuple (d := D) hn v) p =
        (tagEquiv.symm (.inl (.inr F₂.outTag)), padTuple (d := D) hn v) :=
      fun _ => by simp [mkCirc, hn1]
    have hp : padTuple (d := D) hn v ∘ toF₂ = padTuple (d := F₂.dim) hn v :=
      padTuple_proj_eq hn (Nat.le_max_right _ _) v
    simp only [hch, hn1, ↓reduceIte, Bool.and_self]
    rw [hF₂, hp, F₂.computes]

end UniformBoolNC1MultiFamily

end Papers.arxiv_1704_08705
