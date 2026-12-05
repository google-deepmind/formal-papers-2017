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
# DLOGTIME-Uniform `NC¹` Ripple Threshold Comparator

Constructs `UniformBoolNC1MultiFamily.rippleGeThreshold`, comparing a `W`-bit binary integer
computed by a uniform `NC¹` family against an FO-definable threshold `T < 2 ^ W` in depth `O(W)`.
-/

public section

namespace Papers.arxiv_1704_08705

open Cslib.Logic.FO.Ordered (lexEquiv lexRank)

namespace UniformBoolNC1MultiFamily

/-! ### Generic `W`-bit ripple threshold comparator (`val ≥ T`) in `O(W)` depth -/

section RippleGeThreshold

variable {m H : ℕ} {P : ∀ n, 0 < n → (Fin n → Bool) → (Fin (m + H) → Fin n) → Prop}

private abbrev rgD (F : UniformBoolNC1MultiFamily (m + H) P) : ℕ := max F.dim (m + H)

private def rgToOld (F : UniformBoolNC1MultiFamily (m + H) P) : Fin F.dim → Fin (rgD F) :=
  fun i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_left _ _)⟩

private def rgToFree (F : UniformBoolNC1MultiFamily (m + H) P) : Fin m → Fin (rgD F) :=
  fun i => ⟨i.val, lt_of_lt_of_le (by omega) (Nat.le_max_right F.dim (m + H))⟩

private def rgToBit (F : UniformBoolNC1MultiFamily (m + H) P) : Fin H → Fin (rgD F) :=
  fun i => ⟨m + i.val, lt_of_lt_of_le (by omega) (Nat.le_max_right F.dim (m + H))⟩

private def rgMkCmpTuple (F : UniformBoolNC1MultiFamily (m + H) P) {n : ℕ} (hn : 0 < n)
    (v : Fin m → Fin n) (j : Fin H → Fin n) : Fin (rgD F) → Fin n :=
  padTuple (d := rgD F) hn (Fin.append v j)

private theorem rgMkCmpTuple_comp_toFree (F : UniformBoolNC1MultiFamily (m + H) P) {n : ℕ}
    (hn : 0 < n) (v : Fin m → Fin n) (j : Fin H → Fin n) :
    rgMkCmpTuple F hn v j ∘ rgToFree F = v := by
  funext i
  simp only [Function.comp_apply, rgMkCmpTuple, padTuple_apply, rgToFree,
    show i.val < m + H by omega, ↓reduceDIte]
  have : (⟨i.val, by omega⟩ : Fin (m + H)) = Fin.castAdd H i := rfl
  rw [this, Fin.append_left]

private theorem rgMkCmpTuple_comp_toBit (F : UniformBoolNC1MultiFamily (m + H) P) {n : ℕ}
    (hn : 0 < n) (v : Fin m → Fin n) (j : Fin H → Fin n) :
    rgMkCmpTuple F hn v j ∘ rgToBit F = j := by
  funext i
  simp only [Function.comp_apply, rgMkCmpTuple, padTuple_apply, rgToBit,
    show m + i.val < m + H by omega, ↓reduceDIte]
  have : (⟨m + i.val, by omega⟩ : Fin (m + H)) = Fin.natAdd m i := rfl
  rw [this, Fin.append_right]

private theorem rgMkCmpTuple_eq_iff (F : UniformBoolNC1MultiFamily (m + H) P) {n : ℕ} (hn : 0 < n)
    (v : Fin m → Fin n) (j : Fin H → Fin n) (u : Fin (rgD F) → Fin n) :
    rgMkCmpTuple F hn v j = u ↔
      (∀ i : Fin m, v i = u (rgToFree F i)) ∧
      (∀ i : Fin H, j i = u (rgToBit F i)) ∧
      (∀ i : Fin (rgD F), m + H ≤ i.val → (u i).val = 0) := by
  constructor
  · intro hu
    refine ⟨fun i => ?_, fun i => ?_, fun i hi => by
      rw [← hu]; simp [rgMkCmpTuple, padTuple_apply, Nat.not_lt.mpr hi]⟩
    · have hci := congrFun hu (rgToFree F i)
      simp only [rgMkCmpTuple, padTuple_apply, rgToFree,
        show i.val < m + H by omega, ↓reduceDIte] at hci
      have : (⟨i.val, by omega⟩ : Fin (m + H)) = Fin.castAdd H i := rfl
      rw [this, Fin.append_left] at hci; exact hci
    · have hci := congrFun hu (rgToBit F i)
      simp only [rgMkCmpTuple, padTuple_apply, rgToBit,
        show m + i.val < m + H by omega, ↓reduceDIte] at hci
      have : (⟨m + i.val, by omega⟩ : Fin (m + H)) = Fin.natAdd m i := rfl
      rw [this, Fin.append_right] at hci; exact hci
  · rintro ⟨hv, hj, ht⟩
    funext i
    by_cases hi : i.val < m + H
    · simp only [rgMkCmpTuple, padTuple_apply, hi, ↓reduceDIte]
      by_cases him : i.val < m
      · have : (⟨i.val, hi⟩ : Fin (m + H)) = Fin.castAdd H ⟨i.val, him⟩ := rfl
        rw [this, Fin.append_left]; exact hv ⟨i.val, him⟩
      · have : (⟨i.val, hi⟩ : Fin (m + H)) = Fin.natAdd m ⟨i.val - m, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [this, Fin.append_right]
        have hbi := hj ⟨i.val - m, by omega⟩
        have hi' : rgToBit F ⟨i.val - m, by omega⟩ = i := Fin.ext (by dsimp [rgToBit]; omega)
        rwa [hi'] at hbi
    · simp only [rgMkCmpTuple, padTuple_apply, hi, ↓reduceDIte]
      exact Fin.ext (ht i (Nat.le_of_not_lt hi)).symm

private def rgTagEquiv (F : UniformBoolNC1MultiFamily (m + H) P) :
    Fin (F.tags + 2) ≃ (Fin F.tags ⊕ Unit) ⊕ Unit :=
  (finSuccEquivLast.trans (Equiv.optionEquivSumPUnit _)).trans
    ((finSuccEquivLast.trans (Equiv.optionEquivSumPUnit _)).sumCongr (Equiv.refl Unit))

private def rgCmpTag (F : UniformBoolNC1MultiFamily (m + H) P) : Fin (F.tags + 2) :=
  (rgTagEquiv F).symm (.inl (.inr ()))

private def rgRootTag (F : UniformBoolNC1MultiFamily (m + H) P) : Fin (F.tags + 2) :=
  (rgTagEquiv F).symm (.inr ())

private noncomputable def rgLtWFOM (isWidthFOM : FOMFormula emptyLanguage (Fin H)) :
    FOMFormula emptyLanguage (Fin H) :=
  FOMFormula.exs H (FOMFormula.and (isWidthFOM.relabel Sum.inr)
    (FOMFormula.tupleLt Sum.inl Sum.inr))

private theorem rgLtWFOM_isFO {isWidthFOM : FOMFormula emptyLanguage (Fin H)}
    (hW_isFO : FOMFormula.IsFO isWidthFOM) : FOMFormula.IsFO (rgLtWFOM isWidthFOM) :=
  FOMFormula.isFO_exs _ _ ⟨FOMFormula.isFO_relabel _ _ hW_isFO, FOMFormula.isFO_tupleLt _ _⟩

private theorem rgLtWFOM_realize {W : ℕ → ℕ} (hW_lt : ∀ n, 2 ≤ n → W n < n ^ H)
    {isWidthFOM : FOMFormula emptyLanguage (Fin H)}
    (hW_spec : ∀ n, 2 ≤ n → ∀ w : Fin H → Fin n, isWidthFOM.Realize w ↔ lexRank w = W n)
    {n : ℕ} (hn : 2 ≤ n) (j : Fin H → Fin n) :
    (rgLtWFOM isWidthFOM).Realize j ↔ lexRank j < W n := by
  simp only [rgLtWFOM, FOMFormula.realize_exs, FOMFormula.realize_and, FOMFormula.realize_relabel,
    FOMFormula.realize_tupleLt, Sum.elim_inl, Sum.elim_inr]
  have c1 : ∀ w : Fin H → Fin n,
      (Sum.elim j w ∘ (Sum.inr : Fin H → Fin H ⊕ Fin H)) = w := fun _ => by funext i; rfl
  simp_rw [c1, hW_spec n hn]
  change (∃ w : Fin H → Fin n, lexRank w = W n ∧ lexRank j < lexRank w) ↔ _
  constructor
  · rintro ⟨w, hw, hlt⟩; omega
  · intro hlt
    let w : Fin H → Fin n := lexEquiv.symm ⟨W n, hW_lt n hn⟩
    have hw : lexRank w = W n := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    exact ⟨w, hw, by omega⟩

private noncomputable def rgThreshBitFOM (isThreshFOM : FOMFormula emptyLanguage (Fin H)) :
    FOMFormula emptyLanguage (Fin H) :=
  FOMFormula.exs H (FOMFormula.and (isThreshFOM.relabel Sum.inr)
    ((tupleBitRelFOM H).relabel Sum.swap))

private theorem rgThreshBitFOM_isFO {isThreshFOM : FOMFormula emptyLanguage (Fin H)}
    (hT_isFO : FOMFormula.IsFO isThreshFOM) : FOMFormula.IsFO (rgThreshBitFOM isThreshFOM) :=
  FOMFormula.isFO_exs _ _ ⟨FOMFormula.isFO_relabel _ _ hT_isFO,
    FOMFormula.isFO_relabel _ _ (isFO_tupleBitRelFOM H)⟩

private theorem rgThreshBitFOM_realize {T : ℕ → ℕ} (hT_lt : ∀ n, 2 ≤ n → T n < n ^ H)
    {isThreshFOM : FOMFormula emptyLanguage (Fin H)}
    (hT_spec : ∀ n, 2 ≤ n → ∀ t : Fin H → Fin n, isThreshFOM.Realize t ↔ lexRank t = T n)
    {n : ℕ} (hn : 2 ≤ n) (j : Fin H → Fin n) :
    (rgThreshBitFOM isThreshFOM).Realize j ↔ (T n).testBit (lexRank j) = true := by
  simp only [rgThreshBitFOM, FOMFormula.realize_exs, FOMFormula.realize_and,
    FOMFormula.realize_relabel]
  have c1 : ∀ t : Fin H → Fin n,
      (Sum.elim j t ∘ (Sum.inr : Fin H → Fin H ⊕ Fin H)) = t := fun _ => by funext i; rfl
  have c2 : ∀ t : Fin H → Fin n, (Sum.elim j t ∘ Sum.swap) = Sum.elim t j :=
    fun _ => by funext z; cases z <;> rfl
  simp_rw [c1, c2, hT_spec n hn, realize_tupleBitRelFOM (by omega : 0 < n) H]
  constructor
  · rintro ⟨t, ht, hb⟩; rwa [ht] at hb
  · intro hb
    let t : Fin H → Fin n := lexEquiv.symm ⟨T n, hT_lt n hn⟩
    have ht : lexRank t = T n := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    exact ⟨t, ht, by rwa [ht]⟩

private noncomputable def rgIsWPredFOM (isWidthFOM : FOMFormula emptyLanguage (Fin H)) :
    FOMFormula emptyLanguage (Fin H) :=
  FOMFormula.exs H (FOMFormula.and (isWidthFOM.relabel Sum.inr) (tupleSuccFOM H))

private theorem rgIsWPredFOM_isFO {isWidthFOM : FOMFormula emptyLanguage (Fin H)}
    (hW_isFO : FOMFormula.IsFO isWidthFOM) : FOMFormula.IsFO (rgIsWPredFOM isWidthFOM) :=
  FOMFormula.isFO_exs _ _ ⟨FOMFormula.isFO_relabel _ _ hW_isFO, isFO_tupleSuccFOM H⟩

private theorem rgIsWPredFOM_realize {W : ℕ → ℕ}
    (hW_pos : ∀ n, 2 ≤ n → 1 ≤ W n) (hW_lt : ∀ n, 2 ≤ n → W n < n ^ H)
    {isWidthFOM : FOMFormula emptyLanguage (Fin H)}
    (hW_spec : ∀ n, 2 ≤ n → ∀ w : Fin H → Fin n, isWidthFOM.Realize w ↔ lexRank w = W n)
    {n : ℕ} (hn : 2 ≤ n) (j : Fin H → Fin n) :
    (rgIsWPredFOM isWidthFOM).Realize j ↔ lexRank j = W n - 1 := by
  simp only [rgIsWPredFOM, FOMFormula.realize_exs, FOMFormula.realize_and,
    FOMFormula.realize_relabel, realize_tupleSuccFOM]
  have c1 : ∀ w : Fin H → Fin n,
      (Sum.elim j w ∘ (Sum.inr : Fin H → Fin H ⊕ Fin H)) = w := fun _ => by funext i; rfl
  simp_rw [c1, hW_spec n hn]
  have hpos := hW_pos n hn
  constructor
  · rintro ⟨w, hw, hs⟩; omega
  · intro hj
    let w : Fin H → Fin n := lexEquiv.symm ⟨W n, hW_lt n hn⟩
    have hw : lexRank w = W n := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    exact ⟨w, hw, by omega⟩

private noncomputable def rgCirc (W T : ℕ → ℕ)
    (hW_pos : ∀ n, 2 ≤ n → 1 ≤ W n) (hW_lt : ∀ n, 2 ≤ n → W n < n ^ H)
    (F : UniformBoolNC1MultiFamily (m + H) P) (n : ℕ) (hn : 0 < n) :
    BoolNC1Circuit (Fin (F.tags + 2) × (Fin (rgD F) → Fin n)) n :=
  let d0 := (F.circuit n hn).depth
  if hn2 : 2 ≤ n then
    have hWpos := hW_pos n hn2
    have hWlt := hW_lt n hn2
    { depth := d0 + W n + 1
      level := fun g => match rgTagEquiv F g.1 with
        | .inl (.inl s) =>
            ⟨((F.circuit n hn).level (s, g.2 ∘ rgToOld F)).val, by
              have := ((F.circuit n hn).level (s, g.2 ∘ rgToOld F)).isLt; omega⟩
        | .inl (.inr ()) =>
            let j := lexRank (g.2 ∘ rgToBit F)
            if hj : j < W n then ⟨d0 + 1 + j, by omega⟩ else ⟨0, by omega⟩
        | .inr () => Fin.last (d0 + W n + 1)
      kind := fun g => match rgTagEquiv F g.1 with
        | .inl (.inl s) => (F.circuit n hn).kind (s, g.2 ∘ rgToOld F)
        | .inl (.inr ()) =>
            let j := lexRank (g.2 ∘ rgToBit F)
            if j < W n then
              if j = 0 then (if (T n).testBit 0 then .and else .const true)
              else (if (T n).testBit j then .and else .or)
            else .const false
        | .inr () => .and
      inputPos := fun g => match rgTagEquiv F g.1 with
        | .inl (.inl s) => (F.circuit n hn).inputPos (s, g.2 ∘ rgToOld F)
        | .inl (.inr ()) => ⟨0, hn⟩
        | .inr () => ⟨0, hn⟩
      child := fun g p => match rgTagEquiv F g.1 with
        | .inl (.inl s) =>
            let ch := (F.circuit n hn).child (s, g.2 ∘ rgToOld F) p
            ((rgTagEquiv F).symm (.inl (.inl ch.1)), padTuple (d := rgD F) hn ch.2)
        | .inl (.inr ()) =>
            let j := lexRank (g.2 ∘ rgToBit F)
            if hj : j < W n then
              if hj0 : j = 0 then
                if (T n).testBit 0 then
                  ((rgTagEquiv F).symm (.inl (.inl F.outTag)),
                    rgMkCmpTuple F hn (g.2 ∘ rgToFree F) (g.2 ∘ rgToBit F))
                else g
              else
                if p = 0 then
                  ((rgTagEquiv F).symm (.inl (.inl F.outTag)),
                    rgMkCmpTuple F hn (g.2 ∘ rgToFree F) (g.2 ∘ rgToBit F))
                else
                  (rgCmpTag F, rgMkCmpTuple F hn (g.2 ∘ rgToFree F)
                    (lexEquiv.symm ⟨j - 1, by omega⟩))
            else g
        | .inr () =>
            (rgCmpTag F, rgMkCmpTuple F hn (g.2 ∘ rgToFree F) (lexEquiv.symm ⟨W n - 1, by omega⟩))
      level_lt_left := fun g hg => by
        cases ht : rgTagEquiv F g.1 with
        | inl ab => cases ab with
          | inl s =>
              simp only [ht] at hg ⊢
              rw [Fin.lt_def]; dsimp only
              have hlt := (F.circuit n hn).level_lt_left (s, g.2 ∘ rgToOld F) hg
              have hpad : padTuple (d := rgD F) hn
                  ((F.circuit n hn).child (s, g.2 ∘ rgToOld F) 0).2 ∘ rgToOld F =
                  ((F.circuit n hn).child (s, g.2 ∘ rgToOld F) 0).2 :=
                funext fun i => by simp [padTuple_apply, rgToOld, i.isLt]
              simp only [Equiv.apply_symm_apply, hpad]; exact hlt
          | inr _ =>
              simp only [ht] at hg ⊢
              by_cases hj : lexRank (g.2 ∘ rgToBit F) < W n
              · by_cases hj0 : lexRank (g.2 ∘ rgToBit F) = 0
                · by_cases htb : (T n).testBit 0 = true
                  · simp only [hj, ↓reduceDIte]
                    simp only [hj0, htb, ↓reduceDIte, ↓reduceIte, Equiv.apply_symm_apply]
                    rw [Fin.lt_def]; dsimp only
                    exact Nat.lt_of_lt_of_le (Fin.isLt _) (by omega)
                  · simp only [hj, ↓reduceIte] at hg
                    simp only [hj0, ↓reduceIte] at hg
                    simp only [htb, Bool.false_eq_true, ↓reduceIte] at hg
                    rcases hg with h | h | h <;> cases h
                · simp only [hj, hj0, ↓reduceDIte, ↓reduceIte, Equiv.apply_symm_apply]
                  rw [Fin.lt_def]; dsimp only
                  exact Nat.lt_of_lt_of_le (Fin.isLt _) (by omega)
              · simp only [hj, ↓reduceIte] at hg; rcases hg with h | h | h <;> cases h
        | inr _ =>
            rw [Fin.lt_def]
            simp only [rgCmpTag, Equiv.apply_symm_apply, Fin.val_last]
            dsimp only [d0]
            split_ifs <;> (dsimp only; omega)
      level_lt_right := fun g hg => by
        cases ht : rgTagEquiv F g.1 with
        | inl ab => cases ab with
          | inl s =>
              simp only [ht] at hg ⊢
              rw [Fin.lt_def]; dsimp only
              have hlt := (F.circuit n hn).level_lt_right (s, g.2 ∘ rgToOld F) hg
              have hpad : padTuple (d := rgD F) hn
                  ((F.circuit n hn).child (s, g.2 ∘ rgToOld F) 1).2 ∘ rgToOld F =
                  ((F.circuit n hn).child (s, g.2 ∘ rgToOld F) 1).2 :=
                funext fun i => by simp [padTuple_apply, rgToOld, i.isLt]
              simp only [Equiv.apply_symm_apply, hpad]; exact hlt
          | inr _ =>
              simp only [ht] at hg ⊢
              by_cases hj : lexRank (g.2 ∘ rgToBit F) < W n
              · by_cases hj0 : lexRank (g.2 ∘ rgToBit F) = 0
                · by_cases htb : (T n).testBit 0 = true
                  · simp only [hj, ↓reduceDIte]
                    simp only [hj0, htb, ↓reduceDIte, ↓reduceIte, Equiv.apply_symm_apply]
                    rw [Fin.lt_def]; dsimp only
                    exact Nat.lt_of_lt_of_le (Fin.isLt _) (by omega)
                  · simp only [hj, ↓reduceIte] at hg
                    simp only [hj0, ↓reduceIte] at hg
                    simp only [htb, Bool.false_eq_true, ↓reduceIte] at hg
                    rcases hg with h | h <;> cases h
                · have h10 : (1 : Fin 2) ≠ 0 := by decide
                  have hpred : lexRank (rgMkCmpTuple F hn (g.2 ∘ rgToFree F)
                      (lexEquiv.symm ⟨lexRank (g.2 ∘ rgToBit F) - 1, by omega⟩) ∘ rgToBit F) =
                      lexRank (g.2 ∘ rgToBit F) - 1 := by
                    rw [rgMkCmpTuple_comp_toBit]
                    change (lexEquiv (lexEquiv.symm _)).val = _
                    rw [lexEquiv.apply_symm_apply]
                  have hlt1 : lexRank (g.2 ∘ rgToBit F) - 1 < W n := by omega
                  simp only [hj, hj0, h10, ↓reduceDIte, ↓reduceIte, rgCmpTag,
                    Equiv.apply_symm_apply, hpred, hlt1]
                  rw [Fin.lt_def]; dsimp only; omega
              · simp only [hj, ↓reduceIte] at hg; rcases hg with h | h <;> cases h
        | inr _ =>
            rw [Fin.lt_def]
            simp only [rgCmpTag, Equiv.apply_symm_apply, Fin.val_last]
            dsimp only [d0]
            split_ifs <;> (dsimp only; omega) }
  else
    { depth := d0 + 1
      level := fun g => match rgTagEquiv F g.1 with
        | .inl (.inl s) =>
            ⟨((F.circuit n hn).level (s, g.2 ∘ rgToOld F)).val, by
              have := ((F.circuit n hn).level (s, g.2 ∘ rgToOld F)).isLt; omega⟩
        | .inl (.inr ()) => ⟨0, by omega⟩
        | .inr () => ⟨0, by omega⟩
      kind := fun g => match rgTagEquiv F g.1 with
        | .inl (.inl s) => (F.circuit n hn).kind (s, g.2 ∘ rgToOld F)
        | .inl (.inr ()) => .const false
        | .inr () => .const false
      inputPos := fun g => match rgTagEquiv F g.1 with
        | .inl (.inl s) => (F.circuit n hn).inputPos (s, g.2 ∘ rgToOld F)
        | .inl (.inr ()) => ⟨0, hn⟩
        | .inr () => ⟨0, hn⟩
      child := fun g p => match rgTagEquiv F g.1 with
        | .inl (.inl s) =>
            let ch := (F.circuit n hn).child (s, g.2 ∘ rgToOld F) p
            ((rgTagEquiv F).symm (.inl (.inl ch.1)), padTuple (d := rgD F) hn ch.2)
        | .inl (.inr ()) => g
        | .inr () => g
      level_lt_left := fun g hg => by
        cases ht : rgTagEquiv F g.1 with
        | inl ab => cases ab with
          | inl s =>
              simp only [ht] at hg ⊢
              rw [Fin.lt_def]; dsimp only
              have hlt := (F.circuit n hn).level_lt_left (s, g.2 ∘ rgToOld F) hg
              have hpad : padTuple (d := rgD F) hn
                  ((F.circuit n hn).child (s, g.2 ∘ rgToOld F) 0).2 ∘ rgToOld F =
                  ((F.circuit n hn).child (s, g.2 ∘ rgToOld F) 0).2 :=
                funext fun i => by simp [padTuple_apply, rgToOld, i.isLt]
              simp only [Equiv.apply_symm_apply, hpad]; exact hlt
          | inr _ => simp only [ht] at hg; rcases hg with h | h | h <;> cases h
        | inr _ => simp only [ht] at hg; rcases hg with h | h | h <;> cases h
      level_lt_right := fun g hg => by
        cases ht : rgTagEquiv F g.1 with
        | inl ab => cases ab with
          | inl s =>
              simp only [ht] at hg ⊢
              rw [Fin.lt_def]; dsimp only
              have hlt := (F.circuit n hn).level_lt_right (s, g.2 ∘ rgToOld F) hg
              have hpad : padTuple (d := rgD F) hn
                  ((F.circuit n hn).child (s, g.2 ∘ rgToOld F) 1).2 ∘ rgToOld F =
                  ((F.circuit n hn).child (s, g.2 ∘ rgToOld F) 1).2 :=
                funext fun i => by simp [padTuple_apply, rgToOld, i.isLt]
              simp only [Equiv.apply_symm_apply, hpad]; exact hlt
          | inr _ => simp only [ht] at hg; rcases hg with h | h <;> cases h
        | inr _ => simp only [ht] at hg; rcases hg with h | h <;> cases h }

private noncomputable def rgEqFreeFOM (F : UniformBoolNC1MultiFamily (m + H) P) :
    FOMFormula emptyLanguage (Fin (rgD F) ⊕ Fin (rgD F)) :=
  FOMFormula.iAnd fun i : Fin m => FOMFormula.eq (.inl (rgToFree F i)) (.inr (rgToFree F i))

private noncomputable def rgEqPrefFOM (F : UniformBoolNC1MultiFamily (m + H) P) :
    FOMFormula emptyLanguage (Fin (rgD F) ⊕ Fin (rgD F)) :=
  FOMFormula.iAnd fun i : Fin (m + H) =>
    FOMFormula.eq (.inl ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_right _ _)⟩)
      (.inr ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_right _ _)⟩)

private noncomputable def rgEqSelfFOM (F : UniformBoolNC1MultiFamily (m + H) P) :
    FOMFormula emptyLanguage (Fin (rgD F) ⊕ Fin (rgD F)) :=
  FOMFormula.iAnd fun i : Fin (rgD F) => FOMFormula.eq (.inl i) (.inr i)

private noncomputable def rgKindFormula (isWidthFOM isThreshFOM : FOMFormula emptyLanguage (Fin H))
    (F : UniformBoolNC1MultiFamily (m + H) P)
    (t : Fin (F.tags + 2)) (k : BoolNC1GateKind) : FOMFormula emptyLanguage (Fin (rgD F)) :=
  match rgTagEquiv F t with
  | .inl (.inl s) => (F.kindFormula s k).relabel (rgToOld F)
  | .inl (.inr ()) =>
      let hGe2 := isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (rgD F))
      let hLt := (rgLtWFOM isWidthFOM).relabel (rgToBit F)
      let hZ := (tupleIsZeroFOM H).relabel (rgToBit F)
      let hTb := (rgThreshBitFOM isThreshFOM).relabel (rgToBit F)
      match k with
      | .and => FOMFormula.and hGe2 (FOMFormula.and hLt hTb)
      | .or => FOMFormula.and hGe2 (FOMFormula.and hLt
          (FOMFormula.and (FOMFormula.not hZ) (FOMFormula.not hTb)))
      | .const true => FOMFormula.and hGe2 (FOMFormula.and hLt
          (FOMFormula.and hZ (FOMFormula.not hTb)))
      | .const false => FOMFormula.or (FOMFormula.not hGe2) (FOMFormula.not hLt)
      | _ => .bot
  | .inr () => match k with
      | .and => isGeTwoFOM.relabel Fin.elim0
      | .const false => isSingletonFOM.relabel Fin.elim0
      | _ => .bot

private theorem rg_kind_isFO {isWidthFOM isThreshFOM : FOMFormula emptyLanguage (Fin H)}
    (hW_isFO : FOMFormula.IsFO isWidthFOM) (hT_isFO : FOMFormula.IsFO isThreshFOM)
    (F : UniformBoolNC1MultiFamily (m + H) P) (t : Fin (F.tags + 2)) (k : BoolNC1GateKind) :
    FOMFormula.IsFO (rgKindFormula isWidthFOM isThreshFOM F t k) := by
  unfold rgKindFormula
  cases rgTagEquiv F t with
  | inl ab => cases ab with
    | inl s => exact FOMFormula.isFO_relabel _ _ (F.kind_isFO s k)
    | inr u =>
        cases u
        have hG : FOMFormula.IsFO (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (rgD F))) :=
          FOMFormula.isFO_relabel _ _ isFO_isGeTwoFOM
        have hL : FOMFormula.IsFO ((rgLtWFOM isWidthFOM).relabel (rgToBit F)) :=
          FOMFormula.isFO_relabel _ _ (rgLtWFOM_isFO hW_isFO)
        have hZ : FOMFormula.IsFO ((tupleIsZeroFOM H).relabel (rgToBit F)) :=
          FOMFormula.isFO_relabel _ _ (isFO_tupleIsZeroFOM H)
        have hT : FOMFormula.IsFO ((rgThreshBitFOM isThreshFOM).relabel (rgToBit F)) :=
          FOMFormula.isFO_relabel _ _ (rgThreshBitFOM_isFO hT_isFO)
        cases k with
        | and => exact ⟨hG, ⟨hL, hT⟩⟩
        | or => exact ⟨hG, ⟨hL, ⟨hZ, hT⟩⟩⟩
        | const b => cases b with
          | true => exact ⟨hG, ⟨hL, ⟨hZ, hT⟩⟩⟩
          | false => exact ⟨hG, hL⟩
        | input | not => exact FOMFormula.isFO_bot
  | inr u => cases u; cases k with
    | and => exact FOMFormula.isFO_relabel _ _ isFO_isGeTwoFOM
    | const b => cases b <;> [exact FOMFormula.isFO_relabel _ _ isFO_isSingletonFOM;
        exact FOMFormula.isFO_bot]
    | input | not | or => exact FOMFormula.isFO_bot

private theorem rg_kind_spec {W T : ℕ → ℕ}
    (hW_pos : ∀ n, 2 ≤ n → 1 ≤ W n) (hW_lt : ∀ n, 2 ≤ n → W n < n ^ H)
    (hT_lt : ∀ n, 2 ≤ n → T n < n ^ H)
    {isWidthFOM isThreshFOM : FOMFormula emptyLanguage (Fin H)}
    (hW_spec : ∀ n, 2 ≤ n → ∀ w : Fin H → Fin n, isWidthFOM.Realize w ↔ lexRank w = W n)
    (hT_spec : ∀ n, 2 ≤ n → ∀ t : Fin H → Fin n, isThreshFOM.Realize t ↔ lexRank t = T n)
    (F : UniformBoolNC1MultiFamily (m + H) P)
    (n : ℕ) (hn : 0 < n) (t : Fin (F.tags + 2)) (k : BoolNC1GateKind) (u : Fin (rgD F) → Fin n) :
    (rgCirc W T hW_pos hW_lt F n hn).kind (t, u) = k ↔
      FOMFormula.Realize (rgKindFormula isWidthFOM isThreshFOM F t k) u := by
  unfold rgKindFormula
  cases h : rgTagEquiv F t with
  | inl ab => cases ab with
    | inl s =>
        by_cases hn2 : 2 ≤ n <;>
          simpa [rgCirc, hn2, h, FOMFormula.realize_relabel] using
            F.kind_spec n hn s k (u ∘ rgToOld F)
    | inr _ =>
        by_cases hn2 : 2 ≤ n
        · simp only [rgCirc, hn2, ↓reduceDIte, h]
          have hG : FOMFormula.Realize
              (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (rgD F))) u ↔ True := by
            simp [FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2]
          have hL := rgLtWFOM_realize hW_lt hW_spec hn2 (u ∘ rgToBit F)
          have hZ := realize_tupleIsZeroFOM hn H (u ∘ rgToBit F)
          have hT := rgThreshBitFOM_realize hT_lt hT_spec hn2 (u ∘ rgToBit F)
          set j := lexRank (u ∘ rgToBit F)
          cases k with
          | input | not =>
              simp only [FOMFormula.realize_bot, iff_false]; split_ifs <;> simp
          | and =>
              simp only [FOMFormula.realize_and, hG, true_and, FOMFormula.realize_relabel, hL, hT]
              by_cases hj : j < W n
              · by_cases hj0 : j = 0 <;> (cases htb : (T n).testBit j <;> simp_all)
              · simp [hj]
          | or =>
              simp only [FOMFormula.realize_and, hG, true_and, FOMFormula.realize_not,
                FOMFormula.realize_relabel, hL, hZ, hT]
              by_cases hj : j < W n
              · by_cases hj0 : j = 0 <;> (cases htb : (T n).testBit j <;> simp_all)
              · simp [hj]
          | const b => cases b with
            | true =>
                simp only [FOMFormula.realize_and, hG, true_and, FOMFormula.realize_not,
                  FOMFormula.realize_relabel, hL, hZ, hT]
                by_cases hj : j < W n
                · by_cases hj0 : j = 0 <;> (cases htb : (T n).testBit j <;> simp_all)
                · simp [hj]
            | false =>
                simp only [FOMFormula.realize_or, FOMFormula.realize_not, hG, not_true_eq_false,
                  false_or, FOMFormula.realize_relabel, hL]
                by_cases hj : j < W n
                · by_cases hj0 : j = 0 <;> (cases htb : (T n).testBit j <;> simp_all)
                · simp [hj]
        · simp only [rgCirc, hn2, ↓reduceDIte, h]
          have hG : ¬ FOMFormula.Realize
              (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (rgD F))) u := by
            simp [FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2]
          cases k with
          | const b => cases b <;> simp [hG]
          | and | or | input | not => simp [hG]
  | inr _ =>
      by_cases hn2 : 2 ≤ n
      · have hn1 : n ≠ 1 := by omega
        simp only [rgCirc, hn2, ↓reduceDIte, h]
        cases k with
        | and => simp [FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2]
        | const b => cases b <;>
            simp [FOMFormula.realize_relabel, realize_isSingletonFOM hn, hn1]
        | input | not | or => simp
      · have hn1 : n = 1 := by omega
        simp only [rgCirc, hn2, ↓reduceDIte, h]
        cases k with
        | and => simp [FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2]
        | const b => cases b <;>
            simp [FOMFormula.realize_relabel, realize_isSingletonFOM hn, hn1]
        | input | not | or => simp

private noncomputable def rgInputFormula (F : UniformBoolNC1MultiFamily (m + H) P)
    (t : Fin (F.tags + 2)) : FOMFormula emptyLanguage (Fin (rgD F) ⊕ Fin 1) :=
  match rgTagEquiv F t with
  | .inl (.inl s) => (F.inputFormula s).relabel (Sum.map (rgToOld F) id)
  | _ => .bot

private theorem rg_input_spec {W T : ℕ → ℕ}
    (hW_pos : ∀ n, 2 ≤ n → 1 ≤ W n) (hW_lt : ∀ n, 2 ≤ n → W n < n ^ H)
    (F : UniformBoolNC1MultiFamily (m + H) P)
    (n : ℕ) (hn : 0 < n) (t : Fin (F.tags + 2)) (u : Fin (rgD F) → Fin n) (i : Fin n)
    (hk : (rgCirc W T hW_pos hW_lt F n hn).kind (t, u) = .input) :
    (rgCirc W T hW_pos hW_lt F n hn).inputPos (t, u) = i ↔
      FOMFormula.Realize (rgInputFormula F t) (Sum.elim u fun _ => i) := by
  unfold rgInputFormula
  by_cases hn2 : 2 ≤ n
  · simp only [rgCirc, hn2, ↓reduceDIte] at hk ⊢
    cases h : rgTagEquiv F t with
    | inl ab => cases ab with
      | inl s =>
          simp only [h] at hk ⊢
          rw [FOMFormula.realize_relabel]
          have hc : (Sum.elim u (fun _ : Fin 1 => i) ∘ Sum.map (rgToOld F) id) =
              Sum.elim (u ∘ rgToOld F) (fun _ => i) := by funext z; cases z <;> rfl
          rw [hc]; exact F.input_spec n hn s (u ∘ rgToOld F) i hk
      | inr _ =>
          simp only [h] at hk
          split_ifs at hk
    | inr _ => simp [h] at hk
  · simp only [rgCirc, hn2, ↓reduceDIte] at hk ⊢
    cases h : rgTagEquiv F t with
    | inl ab => cases ab with
      | inl s =>
          simp only [h] at hk ⊢
          rw [FOMFormula.realize_relabel]
          have hc : (Sum.elim u (fun _ : Fin 1 => i) ∘ Sum.map (rgToOld F) id) =
              Sum.elim (u ∘ rgToOld F) (fun _ => i) := by funext z; cases z <;> rfl
          rw [hc]; exact F.input_spec n hn s (u ∘ rgToOld F) i hk
      | inr _ => simp [h] at hk
    | inr _ => simp [h] at hk

private noncomputable def rgChildFormula (isWidthFOM isThreshFOM : FOMFormula emptyLanguage (Fin H))
    (F : UniformBoolNC1MultiFamily (m + H) P)
    (t₁ t₂ : Fin (F.tags + 2)) (p : Fin 2) :
    FOMFormula emptyLanguage (Fin (rgD F) ⊕ Fin (rgD F)) :=
  match rgTagEquiv F t₁, rgTagEquiv F t₂ with
  | .inl (.inl s₁), .inl (.inl s₂) =>
      FOMFormula.and ((F.childFormula s₁ s₂ p).relabel (Sum.map (rgToOld F) (rgToOld F)))
        ((isZeroTailFOM F.dim (rgD F)).relabel Sum.inr)
  | .inl (.inr ()), .inl (.inl s₂) =>
      if s₂ = F.outTag then
        let hGe2 := isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (rgD F) ⊕ Fin (rgD F))
        let hLt := (rgLtWFOM isWidthFOM).relabel ((Sum.inl : Fin (rgD F) → _) ∘ rgToBit F)
        let hZ := (tupleIsZeroFOM H).relabel ((Sum.inl : Fin (rgD F) → _) ∘ rgToBit F)
        let hTb := (rgThreshBitFOM isThreshFOM).relabel ((Sum.inl : Fin (rgD F) → _) ∘ rgToBit F)
        let active := if p = 0 then
          FOMFormula.or (FOMFormula.and hZ hTb) (FOMFormula.not hZ)
        else FOMFormula.and hZ hTb
        FOMFormula.and hGe2 (FOMFormula.and hLt (FOMFormula.and active
          (FOMFormula.and (rgEqPrefFOM F) ((isZeroTailFOM (m + H) (rgD F)).relabel Sum.inr))))
      else .bot
  | .inl (.inr ()), .inl (.inr ()) =>
      let hGe2 := isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (rgD F) ⊕ Fin (rgD F))
      let hLt := (rgLtWFOM isWidthFOM).relabel ((Sum.inl : Fin (rgD F) → _) ∘ rgToBit F)
      let hZ := (tupleIsZeroFOM H).relabel ((Sum.inl : Fin (rgD F) → _) ∘ rgToBit F)
      let hTb := (rgThreshBitFOM isThreshFOM).relabel ((Sum.inl : Fin (rgD F) → _) ∘ rgToBit F)
      let stepSelf := FOMFormula.and
        (FOMFormula.or (FOMFormula.not hGe2)
          (FOMFormula.or (FOMFormula.not hLt) (FOMFormula.and hZ (FOMFormula.not hTb))))
        (rgEqSelfFOM F)
      if p = 0 then stepSelf
      else
        let stepPred := FOMFormula.and hGe2 (FOMFormula.and hLt
          (FOMFormula.and (FOMFormula.not hZ) (FOMFormula.and (rgEqFreeFOM F)
            (FOMFormula.and
              ((tupleSuccFOM H).relabel
                (Sum.elim ((Sum.inr : Fin (rgD F) → _) ∘ rgToBit F)
                  ((Sum.inl : Fin (rgD F) → _) ∘ rgToBit F)))
              ((isZeroTailFOM (m + H) (rgD F)).relabel Sum.inr)))))
        FOMFormula.or stepPred stepSelf
  | .inr (), .inl (.inr ()) =>
      FOMFormula.and (isGeTwoFOM.relabel Fin.elim0)
        (FOMFormula.and (rgEqFreeFOM F)
          (FOMFormula.and
            ((rgIsWPredFOM isWidthFOM).relabel ((Sum.inr : Fin (rgD F) → _) ∘ rgToBit F))
            ((isZeroTailFOM (m + H) (rgD F)).relabel Sum.inr)))
  | .inr (), .inr () =>
      FOMFormula.and (isSingletonFOM.relabel Fin.elim0) (rgEqSelfFOM F)
  | _, _ => .bot

private theorem rg_child_isFO {isWidthFOM isThreshFOM : FOMFormula emptyLanguage (Fin H)}
    (hW_isFO : FOMFormula.IsFO isWidthFOM) (hT_isFO : FOMFormula.IsFO isThreshFOM)
    (F : UniformBoolNC1MultiFamily (m + H) P)
    (t₁ t₂ : Fin (F.tags + 2)) (p : Fin 2) :
    FOMFormula.IsFO (rgChildFormula isWidthFOM isThreshFOM F t₁ t₂ p) := by
  unfold rgChildFormula
  have hEqF : FOMFormula.IsFO (rgEqFreeFOM F) :=
    FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _
  have hEqP : FOMFormula.IsFO (rgEqPrefFOM F) :=
    FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _
  have hEqS : FOMFormula.IsFO (rgEqSelfFOM F) :=
    FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _
  have hG : FOMFormula.IsFO (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (rgD F) ⊕ Fin (rgD F))) :=
    FOMFormula.isFO_relabel _ _ isFO_isGeTwoFOM
  have hL : FOMFormula.IsFO
      ((rgLtWFOM isWidthFOM).relabel
        ((Sum.inl : Fin (rgD F) → Fin (rgD F) ⊕ Fin (rgD F)) ∘ rgToBit F)) :=
    FOMFormula.isFO_relabel _ _ (rgLtWFOM_isFO hW_isFO)
  have hZ : FOMFormula.IsFO
      ((tupleIsZeroFOM H).relabel
        ((Sum.inl : Fin (rgD F) → Fin (rgD F) ⊕ Fin (rgD F)) ∘ rgToBit F)) :=
    FOMFormula.isFO_relabel _ _ (isFO_tupleIsZeroFOM H)
  have hT : FOMFormula.IsFO
      ((rgThreshBitFOM isThreshFOM).relabel
        ((Sum.inl : Fin (rgD F) → Fin (rgD F) ⊕ Fin (rgD F)) ∘ rgToBit F)) :=
    FOMFormula.isFO_relabel _ _ (rgThreshBitFOM_isFO hT_isFO)
  cases rgTagEquiv F t₁ with
  | inl ab₁ => cases ab₁ with
    | inl s₁ => cases rgTagEquiv F t₂ with
      | inl ab₂ => cases ab₂ with
        | inl s₂ =>
            exact ⟨FOMFormula.isFO_relabel _ _ (F.child_isFO s₁ s₂ p),
              FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM _ _)⟩
        | inr _ => exact FOMFormula.isFO_bot
      | inr _ => exact FOMFormula.isFO_bot
    | inr u => cases u; cases rgTagEquiv F t₂ with
      | inl ab₂ => cases ab₂ with
        | inl s₂ =>
            by_cases hs : s₂ = F.outTag
            · simp only [hs, ↓reduceIte]
              refine ⟨hG, ⟨hL, ⟨?_, ⟨hEqP,
                FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM _ _)⟩⟩⟩⟩
              by_cases hp : p = 0 <;> simp only [hp, ↓reduceIte]
              · exact ⟨⟨hZ, hT⟩, hZ⟩
              · exact ⟨hZ, hT⟩
            · simp only [hs, ↓reduceIte]; exact FOMFormula.isFO_bot
        | inr u =>
            cases u
            dsimp only; split_ifs
            · exact ⟨⟨hG, ⟨hL, ⟨hZ, hT⟩⟩⟩, hEqS⟩
            · exact ⟨⟨hG, ⟨hL, ⟨hZ, ⟨hEqF,
                ⟨FOMFormula.isFO_relabel _ _ (isFO_tupleSuccFOM H),
                  FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM _ _)⟩⟩⟩⟩⟩,
                ⟨⟨hG, ⟨hL, ⟨hZ, hT⟩⟩⟩, hEqS⟩⟩
      | inr _ => exact FOMFormula.isFO_bot
  | inr u => cases u; cases rgTagEquiv F t₂ with
    | inl ab₂ => cases ab₂ with
      | inl _ => exact FOMFormula.isFO_bot
      | inr u =>
          cases u
          exact ⟨hG, ⟨hEqF, ⟨FOMFormula.isFO_relabel _ _ (rgIsWPredFOM_isFO hW_isFO),
            FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM _ _)⟩⟩⟩
    | inr u => cases u; exact ⟨FOMFormula.isFO_relabel _ _ isFO_isSingletonFOM, hEqS⟩

private theorem rg_child_spec {W T : ℕ → ℕ}
    (hW_pos : ∀ n, 2 ≤ n → 1 ≤ W n) (hW_lt : ∀ n, 2 ≤ n → W n < n ^ H)
    (hT_lt : ∀ n, 2 ≤ n → T n < n ^ H)
    {isWidthFOM isThreshFOM : FOMFormula emptyLanguage (Fin H)}
    (hW_spec : ∀ n, 2 ≤ n → ∀ w : Fin H → Fin n, isWidthFOM.Realize w ↔ lexRank w = W n)
    (hT_spec : ∀ n, 2 ≤ n → ∀ t : Fin H → Fin n, isThreshFOM.Realize t ↔ lexRank t = T n)
    (F : UniformBoolNC1MultiFamily (m + H) P)
    (n : ℕ) (hn : 0 < n) (t₁ t₂ : Fin (F.tags + 2)) (p : Fin 2)
    (u₁ u₂ : Fin (rgD F) → Fin n) :
    (rgCirc W T hW_pos hW_lt F n hn).child (t₁, u₁) p = (t₂, u₂) ↔
      FOMFormula.Realize (rgChildFormula isWidthFOM isThreshFOM F t₁ t₂ p) (Sum.elim u₁ u₂) := by
  have hmH : m + H ≤ rgD F := Nat.le_max_right _ _
  unfold rgChildFormula
  cases h1 : rgTagEquiv F t₁ with
  | inl ab₁ => cases ab₁ with
    | inl s₁ => cases h2 : rgTagEquiv F t₂ with
      | inl ab₂ => cases ab₂ with
        | inl s₂ =>
            have hc : (Sum.elim u₁ u₂ ∘ Sum.map (rgToOld F) (rgToOld F)) =
                Sum.elim (u₁ ∘ rgToOld F) (u₂ ∘ rgToOld F) := by funext z; cases z <;> rfl
            by_cases hn2 : 2 ≤ n <;>
              · simp only [rgCirc, hn2, ↓reduceDIte, h1, Prod.mk.injEq,
                  FOMFormula.realize_and, FOMFormula.realize_relabel]
                rw [hc, realize_isZeroTailFOM,
                  ← F.child_spec n hn s₁ s₂ p (u₁ ∘ rgToOld F) (u₂ ∘ rgToOld F)]
                constructor
                · rintro ⟨ht, hu⟩
                  have hs : ((F.circuit n hn).child (s₁, u₁ ∘ rgToOld F) p).1 = s₂ := by
                    have := congrArg (rgTagEquiv F) ht
                    simp only [Equiv.apply_symm_apply, h2] at this
                    injection this with h'; injection h'
                  refine ⟨Prod.ext hs (funext fun i => ?_), fun i hi => by
                    rw [← hu]; simp [padTuple_apply, Nat.not_lt.mpr hi]⟩
                  have hci := congrFun hu (rgToOld F i)
                  simp only [padTuple_apply, rgToOld, i.isLt, ↓reduceDIte] at hci; exact hci
                · rintro ⟨hch, hzero⟩
                  refine ⟨(rgTagEquiv F).injective (by simp [(Prod.mk.inj hch).1, h2]),
                    funext fun i => ?_⟩
                  by_cases hi : i.val < F.dim
                  · rw [(Prod.mk.inj hch).2, padTuple_apply_lt hn _ hi]; rfl
                  · rw [padTuple_apply_ge hn _ (Nat.le_of_not_lt hi)]
                    exact Fin.ext (hzero i (Nat.le_of_not_lt hi)).symm
        | inr _ =>
            by_cases hn2 : 2 ≤ n <;>
              (simp only [rgCirc, hn2, ↓reduceDIte, h1, Prod.mk.injEq, FOMFormula.realize_bot,
                iff_false, not_and];
               intro ht _; have := congrArg (rgTagEquiv F) ht; simp [h2] at this)
      | inr _ =>
          by_cases hn2 : 2 ≤ n <;>
            (simp only [rgCirc, hn2, ↓reduceDIte, h1, Prod.mk.injEq, FOMFormula.realize_bot,
              iff_false, not_and];
             intro ht _; have := congrArg (rgTagEquiv F) ht; simp [h2] at this)
    | inr _ => cases h2 : rgTagEquiv F t₂ with
      | inl ab₂ => cases ab₂ with
        | inl s₂ =>
            have cL : (Sum.elim u₁ u₂ ∘ ((Sum.inl : Fin (rgD F) → _) ∘ rgToBit F)) =
                u₁ ∘ rgToBit F := by funext i; rfl
            by_cases hn2 : 2 ≤ n
            · simp only [rgCirc, hn2, ↓reduceDIte, h1]
              by_cases hs : s₂ = F.outTag
              · subst hs
                simp only [↓reduceIte, FOMFormula.realize_and, FOMFormula.realize_relabel,
                  realize_isGeTwoFOM hn, hn2, true_and, cL, rgLtWFOM_realize hW_lt hW_spec hn2,
                  realize_isZeroTailFOM, rgEqPrefFOM, FOMFormula.realize_iAnd,
                  FOMFormula.realize_eq, Sum.elim_inl, Sum.elim_inr]
                have hpref : (∀ i : Fin (m + H),
                    u₁ ⟨i.val, lt_of_lt_of_le i.isLt hmH⟩ =
                      u₂ ⟨i.val, lt_of_lt_of_le i.isLt hmH⟩) ∧
                    (∀ i : Fin (rgD F), m + H ≤ i.val → (u₂ i).val = 0) ↔
                    rgMkCmpTuple F hn (u₁ ∘ rgToFree F) (u₁ ∘ rgToBit F) = u₂ := by
                  rw [rgMkCmpTuple_eq_iff]
                  constructor
                  · rintro ⟨hp, ht⟩
                    exact ⟨fun i => hp ⟨i.val, by omega⟩, fun i => hp ⟨m + i.val, by omega⟩, ht⟩
                  · rintro ⟨hf, hb, ht⟩
                    refine ⟨fun i => ?_, ht⟩
                    by_cases hi : i.val < m
                    · exact hf ⟨i.val, hi⟩
                    · have := hb ⟨i.val - m, by omega⟩
                      have hi' : rgToBit F ⟨i.val - m, by omega⟩ =
                          ⟨i.val, lt_of_lt_of_le i.isLt hmH⟩ :=
                        Fin.ext (by dsimp [rgToBit]; omega)
                      simp only [Function.comp_apply] at this
                      rwa [hi'] at this
                have htag : (rgTagEquiv F).symm (.inl (.inl F.outTag)) = t₂ :=
                  (rgTagEquiv F).injective (by simp [h2])
                have hnot_self : t₁ ≠ t₂ := fun heq => by
                  have := congrArg (rgTagEquiv F) heq; simp [h1, h2] at this
                have hnot_cmp : rgCmpTag F ≠ t₂ := fun heq => by
                  have := congrArg (rgTagEquiv F) heq; simp [rgCmpTag, h2] at this
                by_cases hj : lexRank (u₁ ∘ rgToBit F) < W n
                · by_cases hj0 : lexRank (u₁ ∘ rgToBit F) = 0
                  · by_cases htb : (T n).testBit 0 = true
                    · simp only [hj, ↓reduceDIte]
                      simp only [hj0, htb, ↓reduceDIte, ↓reduceIte, Prod.mk.injEq, htag,
                        true_and, ← hpref]
                      fin_cases p <;>
                        simp [Fin.zero_eta, Fin.mk_one, FOMFormula.realize_or,
                          FOMFormula.realize_and, FOMFormula.realize_not,
                          FOMFormula.realize_relabel, cL, realize_tupleIsZeroFOM hn H,
                          rgThreshBitFOM_realize hT_lt hT_spec hn2, hj0, htb]
                    · simp only [hj, ↓reduceDIte]
                      simp only [hj0, htb, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte,
                        Prod.mk.injEq, hnot_self, false_and, true_and, false_iff, not_and]
                      intro hact _
                      fin_cases p <;>
                        simp [Fin.zero_eta, Fin.mk_one, FOMFormula.realize_or,
                          FOMFormula.realize_and, FOMFormula.realize_not,
                          FOMFormula.realize_relabel, cL, realize_tupleIsZeroFOM hn H,
                          rgThreshBitFOM_realize hT_lt hT_spec hn2, hj0, htb] at hact
                  · simp only [hj, ↓reduceDIte]
                    fin_cases p
                    · simp only [Fin.zero_eta, hj0, ↓reduceDIte, ↓reduceIte, Prod.mk.injEq,
                        htag, true_and, ← hpref, FOMFormula.realize_or, FOMFormula.realize_and,
                        FOMFormula.realize_not, FOMFormula.realize_relabel, cL,
                        realize_tupleIsZeroFOM hn H, not_false_eq_true, or_true]; rfl
                    · simp only [Fin.mk_one, hj0, ↓reduceDIte, show (1 : Fin 2) ≠ 0 by decide,
                        ↓reduceIte, Prod.mk.injEq, hnot_cmp, false_and, true_and,
                        FOMFormula.realize_and, FOMFormula.realize_relabel, cL,
                        realize_tupleIsZeroFOM hn H]
                · simp only [hj, ↓reduceDIte, Prod.mk.injEq, hnot_self, false_and]
              · simp only [hs, ↓reduceIte, FOMFormula.realize_bot, iff_false]
                split_ifs <;>
                  · intro h; have := congrArg (fun g => rgTagEquiv F g.1) h
                    simp [rgCmpTag, h1, h2, Ne.symm hs] at this
            · simp only [rgCirc, hn2, ↓reduceDIte, h1, Prod.mk.injEq]
              by_cases hs : s₂ = F.outTag
              · simp only [hs, ↓reduceIte, FOMFormula.realize_and, FOMFormula.realize_relabel,
                  realize_isGeTwoFOM hn, hn2, false_and, iff_false, not_and]
                intro ht _; have := congrArg (rgTagEquiv F) ht; simp [h1, h2] at this
              · simp only [hs, ↓reduceIte, FOMFormula.realize_bot, iff_false, not_and]
                intro ht _; have := congrArg (rgTagEquiv F) ht; simp [h1, h2] at this
        | inr _ =>
            have ht12 : t₁ = t₂ := (rgTagEquiv F).injective (h1.trans h2.symm)
            have ht_cmp : rgCmpTag F = t₂ := (rgTagEquiv F).injective (by simp [rgCmpTag, h2])
            have hnot_old : (rgTagEquiv F).symm (.inl (.inl F.outTag)) ≠ t₂ := fun heq => by
              have := congrArg (rgTagEquiv F) heq; simp [h2] at this
            have cL : (Sum.elim u₁ u₂ ∘ ((Sum.inl : Fin (rgD F) → _) ∘ rgToBit F)) =
                u₁ ∘ rgToBit F := by funext i; rfl
            have cS : (Sum.elim u₁ u₂ ∘
                Sum.elim ((Sum.inr : Fin (rgD F) → _) ∘ rgToBit F)
                  ((Sum.inl : Fin (rgD F) → _) ∘ rgToBit F)) =
                Sum.elim (u₂ ∘ rgToBit F) (u₁ ∘ rgToBit F) := by funext z; cases z <;> rfl
            by_cases hn2 : 2 ≤ n
            · simp only [rgCirc, hn2, ↓reduceDIte, h1]
              fin_cases p
              · simp only [Fin.zero_eta, ↓reduceIte, FOMFormula.realize_and, FOMFormula.realize_or,
                  FOMFormula.realize_not, FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2,
                  not_true_eq_false, false_or, cL, rgLtWFOM_realize hW_lt hW_spec hn2,
                  realize_tupleIsZeroFOM hn H, rgThreshBitFOM_realize hT_lt hT_spec hn2,
                  rgEqSelfFOM, FOMFormula.realize_iAnd, FOMFormula.realize_eq,
                  Sum.elim_inl, Sum.elim_inr]
                by_cases hj : lexRank (u₁ ∘ rgToBit F) < W n
                · simp only [hj, ↓reduceDIte]
                  by_cases hj0 : lexRank (u₁ ∘ rgToBit F) = 0
                  · by_cases htb : (T n).testBit 0 = true
                    · simp [hj0, htb, hnot_old]
                    · simp only [hj0, htb, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte,
                        Prod.mk.injEq, ht12, true_and, not_true_eq_false, false_or,
                        not_false_eq_true, and_self]
                      exact ⟨fun h i => congrFun h i, fun h => funext h⟩
                  · simp [hj0, hnot_old]
                · simp only [hj, ↓reduceDIte, Prod.mk.injEq, ht12, true_and, not_false_eq_true,
                    true_or]
                  exact ⟨fun h i => congrFun h i, fun h => funext h⟩
              · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
                  FOMFormula.realize_or, FOMFormula.realize_and, FOMFormula.realize_not,
                  FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2, true_and,
                  not_true_eq_false, false_or, cL, cS, rgLtWFOM_realize hW_lt hW_spec hn2,
                  realize_tupleIsZeroFOM hn H, rgThreshBitFOM_realize hT_lt hT_spec hn2,
                  realize_tupleSuccFOM, realize_isZeroTailFOM, rgEqFreeFOM, rgEqSelfFOM,
                  FOMFormula.realize_iAnd, FOMFormula.realize_eq, Sum.elim_inl, Sum.elim_inr]
                by_cases hj : lexRank (u₁ ∘ rgToBit F) < W n
                · simp only [hj, ↓reduceDIte]
                  by_cases hj0 : lexRank (u₁ ∘ rgToBit F) = 0
                  · by_cases htb : (T n).testBit 0 = true
                    · simp [hj0, htb, hnot_old]
                    · simp only [hj0, htb, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte,
                        Prod.mk.injEq, ht12, true_and, not_true_eq_false, false_and, false_or,
                        not_false_eq_true, and_self]
                      exact ⟨fun h i => congrFun h i, fun h => funext h⟩
                  · simp only [hj0, ↓reduceDIte, Prod.mk.injEq, ht_cmp, true_and,
                      not_false_eq_true, not_true_eq_false, false_and, or_false,
                      rgMkCmpTuple_eq_iff]
                    constructor
                    · rintro ⟨hf, hb, ht⟩
                      refine ⟨hf, ?_, ht⟩
                      have hlt1 : lexRank (u₁ ∘ rgToBit F) - 1 < n ^ H := by
                        have := hW_lt n hn2; omega
                      have heq : u₂ ∘ rgToBit F =
                          lexEquiv.symm ⟨lexRank (u₁ ∘ rgToBit F) - 1, hlt1⟩ :=
                        funext fun i => (hb i).symm
                      rw [heq]
                      have hr : lexRank (lexEquiv.symm
                          ⟨lexRank (u₁ ∘ rgToBit F) - 1, hlt1⟩ : Fin H → Fin n) =
                          lexRank (u₁ ∘ rgToBit F) - 1 := by
                        change (lexEquiv (lexEquiv.symm _)).val = _
                        rw [lexEquiv.apply_symm_apply]
                      omega
                    · rintro ⟨hf, hsucc, ht⟩
                      refine ⟨hf, fun i => ?_, ht⟩
                      have hlt1 : lexRank (u₁ ∘ rgToBit F) - 1 < n ^ H := by
                        have := hW_lt n hn2; omega
                      have heq : lexEquiv.symm ⟨lexRank (u₁ ∘ rgToBit F) - 1, hlt1⟩ =
                          u₂ ∘ rgToBit F :=
                        lexEquiv.injective (Fin.ext (by
                          change (lexEquiv (lexEquiv.symm _)).val = lexRank (u₂ ∘ rgToBit F)
                          rw [lexEquiv.apply_symm_apply]; dsimp only; omega))
                      exact congrFun heq i
                · simp only [hj, ↓reduceDIte, Prod.mk.injEq, ht12, true_and, false_and, false_or,
                    not_false_eq_true, true_or]
                  exact ⟨fun h i => congrFun h i, fun h => funext h⟩
            · simp only [rgCirc, hn2, ↓reduceDIte, h1]
              simp only [Prod.mk.injEq, ht12, true_and]
              fin_cases p <;>
                · simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
                    FOMFormula.realize_or, FOMFormula.realize_and, FOMFormula.realize_not,
                    FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2, false_and, false_or,
                    not_false_eq_true, true_or, true_and, rgEqSelfFOM, FOMFormula.realize_iAnd,
                    FOMFormula.realize_eq, Sum.elim_inl, Sum.elim_inr]
                  exact ⟨fun h i => congrFun h i, fun h => funext h⟩
      | inr _ =>
          by_cases hn2 : 2 ≤ n
          · simp only [rgCirc, hn2, ↓reduceDIte, h1, FOMFormula.realize_bot, iff_false]
            split_ifs <;>
              · intro h; have := congrArg (fun g => rgTagEquiv F g.1) h
                simp [rgCmpTag, h1, h2] at this
          · simp only [rgCirc, hn2, ↓reduceDIte, h1, Prod.mk.injEq, FOMFormula.realize_bot,
              iff_false, not_and]
            intro ht _; have := congrArg (rgTagEquiv F) ht; simp [h1, h2] at this
  | inr _ => cases h2 : rgTagEquiv F t₂ with
    | inl ab₂ => cases ab₂ with
      | inl _ =>
          by_cases hn2 : 2 ≤ n <;>
            (simp only [rgCirc, hn2, ↓reduceDIte, h1, Prod.mk.injEq, FOMFormula.realize_bot,
              iff_false, not_and];
             intro ht _; have := congrArg (rgTagEquiv F) ht; simp [rgCmpTag, h1, h2] at this)
      | inr _ =>
          have ht_cmp : rgCmpTag F = t₂ := (rgTagEquiv F).injective (by simp [rgCmpTag, h2])
          by_cases hn2 : 2 ≤ n
          · have cR : (Sum.elim u₁ u₂ ∘ ((Sum.inr : Fin (rgD F) → _) ∘ rgToBit F)) =
                u₂ ∘ rgToBit F := by funext i; rfl
            simp only [rgCirc, ↓reduceDIte, h1, Prod.mk.injEq, ht_cmp, true_and,
              FOMFormula.realize_and, FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2,
              cR, rgIsWPredFOM_realize hW_pos hW_lt hW_spec hn2, realize_isZeroTailFOM,
              rgEqFreeFOM, FOMFormula.realize_iAnd, FOMFormula.realize_eq,
              Sum.elim_inl, Sum.elim_inr, rgMkCmpTuple_eq_iff]
            constructor
            · rintro ⟨hf, hb, ht⟩
              refine ⟨hf, ?_, ht⟩
              have heq : u₂ ∘ rgToBit F = lexEquiv.symm ⟨W n - 1, by
                  have := hW_lt n hn2; omega⟩ := funext fun i => (hb i).symm
              rw [heq]
              change (lexEquiv (lexEquiv.symm _)).val = _
              rw [lexEquiv.apply_symm_apply]
            · rintro ⟨hf, hpred, ht⟩
              refine ⟨hf, fun i => ?_, ht⟩
              have heq : lexEquiv.symm ⟨W n - 1, by
                  have := hW_lt n hn2; omega⟩ = u₂ ∘ rgToBit F :=
                lexEquiv.injective (Fin.ext (by
                  change (lexEquiv (lexEquiv.symm _)).val = lexRank (u₂ ∘ rgToBit F)
                  rw [lexEquiv.apply_symm_apply]; exact hpred.symm))
              exact congrFun heq i
          · simp only [rgCirc, hn2, ↓reduceDIte, h1, Prod.mk.injEq, FOMFormula.realize_and,
              FOMFormula.realize_relabel, realize_isGeTwoFOM hn, false_and, iff_false, not_and]
            intro ht _; have := congrArg (rgTagEquiv F) ht; simp [h1, h2] at this
    | inr _ =>
        have ht12 : t₁ = t₂ := (rgTagEquiv F).injective (h1.trans h2.symm)
        by_cases hn2 : 2 ≤ n
        · have hn1 : n ≠ 1 := by omega
          simp only [rgCirc, hn2, ↓reduceDIte, h1, Prod.mk.injEq, FOMFormula.realize_and,
            FOMFormula.realize_relabel, realize_isSingletonFOM hn, hn1, false_and, iff_false,
            not_and]
          intro ht _; have := congrArg (rgTagEquiv F) ht; simp [rgCmpTag, h2] at this
        · have hn1 : n = 1 := by omega
          simp only [rgCirc, hn2, ↓reduceDIte, h1]
          simp only [Prod.mk.injEq, ht12, true_and,
            FOMFormula.realize_and, FOMFormula.realize_relabel, realize_isSingletonFOM hn, hn1,
            true_and, rgEqSelfFOM, FOMFormula.realize_iAnd, FOMFormula.realize_eq,
            Sum.elim_inl, Sum.elim_inr]
          exact ⟨fun h i => congrFun h i, fun h => funext h⟩

private theorem rg_computes {W T : ℕ → ℕ}
    (hW_pos : ∀ n, 2 ≤ n → 1 ≤ W n) (hW_lt : ∀ n, 2 ≤ n → W n < n ^ H)
    (hT_lt_pow : ∀ n, 2 ≤ n → T n < 2 ^ W n)
    (F : UniformBoolNC1MultiFamily (m + H) P)
    (n : ℕ) (hn : 0 < n) (x : Fin n → Bool) (v : Fin m → Fin n) :
    (rgCirc W T hW_pos hW_lt F n hn).evalGate x (rgRootTag F, padTuple (d := rgD F) hn v) = true ↔
      (2 ≤ n ∧ T n ≤ bitStreamVal (fun i =>
        if hi : i < n ^ H then
          @decide (P n hn x (Fin.append v (lexEquiv.symm ⟨i, hi⟩))) (Classical.propDecidable _)
        else false) (W n)) := by
  have hFdim : F.dim ≤ rgD F := Nat.le_max_left _ _
  by_cases hn2 : 2 ≤ n
  · have hold : ∀ (s : Fin F.tags) (u : Fin (rgD F) → Fin n),
        (rgCirc W T hW_pos hW_lt F n hn).evalGate x ((rgTagEquiv F).symm (.inl (.inl s)), u) =
          (F.circuit n hn).evalGate x (s, u ∘ rgToOld F) := by
      let S : Fin (F.tags + 2) × (Fin (rgD F) → Fin n) → Prop :=
        fun g => ∃ s, rgTagEquiv F g.1 = .inl (.inl s)
      let proj : ∀ g, S g → Fin F.tags × (Fin F.dim → Fin n) :=
        fun g hg => (hg.choose, g.2 ∘ rgToOld F)
      have hpt : ∀ g (hg : S g), rgTagEquiv F g.1 = .inl (.inl (proj g hg).1) :=
        fun _ hg => hg.choose_spec
      let emb : Fin F.tags × (Fin F.dim → Fin n) → Fin (F.tags + 2) × (Fin (rgD F) → Fin n) :=
        fun h => ((rgTagEquiv F).symm (.inl (.inl h.1)), padTuple (d := rgD F) hn h.2)
      have hemb : ∀ h, S (emb h) := fun h => ⟨h.1, by simp [emb]⟩
      have hpe : ∀ h, proj (emb h) (hemb h) = h := fun h => Prod.ext (by
        have := hpt (emb h) (hemb h); simp only [emb, Equiv.apply_symm_apply] at this
        injection this with h'; injection h' with h''; exact h''.symm)
        (funext fun i => by simp [proj, emb, padTuple_apply, rgToOld, i.isLt])
      have hsim := BoolNC1Circuit.evalGate_eq_of_embed (F.circuit n hn)
        (rgCirc W T hW_pos hW_lt F n hn) x S proj emb hemb hpe
        (fun g hg => by
          have hL : ∀ {p : Prop} [Decidable p]
              {a : p → BoolNC1Circuit (Fin (F.tags + 2) × (Fin (rgD F) → Fin n)) n}
              {b : ¬ p → BoolNC1Circuit (Fin (F.tags + 2) × (Fin (rgD F) → Fin n)) n} (hp : p),
              ((dite p a b).level g).val = ((a hp).level g).val := by
            intro p hdec a b hp; cases hdec with | isFalse h => exact absurd hp h | isTrue _ => rfl
          unfold rgCirc; dsimp only; rw [hL hn2]; simp only [hpt g hg]; rfl)
        (fun g hg => by simp only [rgCirc, hn2, ↓reduceDIte, hpt g hg]; rfl)
        (fun g hg => by simp only [rgCirc, hn2, ↓reduceDIte, hpt g hg]; rfl)
        (fun g hg _ => by simp only [rgCirc, hn2, ↓reduceDIte, hpt g hg, emb]; rfl)
        (fun g hg _ => by simp only [rgCirc, hn2, ↓reduceDIte, hpt g hg, emb]; rfl)
      intro s u
      have hS : S ((rgTagEquiv F).symm (.inl (.inl s)), u) := ⟨s, by simp⟩
      have h1 := hsim _ hS
      have hpr : proj _ hS = (s, u ∘ rgToOld F) := Prod.ext (by
        have h2 := hpt _ hS; simp only [Equiv.apply_symm_apply] at h2
        injection h2 with h2'; injection h2' with h2''; exact h2''.symm) rfl
      rwa [hpr] at h1
    let f : ℕ → Bool := fun i =>
      if hi : i < n ^ H then
        @decide (P n hn x (Fin.append v (lexEquiv.symm ⟨i, hi⟩))) (Classical.propDecidable _)
      else false
    have hbit_eval : ∀ (j : ℕ) (hj : j < n ^ H),
        ((rgCirc W T hW_pos hW_lt F n hn).evalGate x ((rgTagEquiv F).symm (.inl (.inl F.outTag)),
          rgMkCmpTuple F hn v (lexEquiv.symm ⟨j, hj⟩)) = true) ↔ f j = true := by
      intro j hj
      have hp : rgMkCmpTuple F hn v (lexEquiv.symm ⟨j, hj⟩) ∘ rgToOld F =
          padTuple (d := F.dim) hn (Fin.append v (lexEquiv.symm ⟨j, hj⟩)) :=
        padTuple_proj_eq hn hFdim _
      rw [hold, hp, F.computes]; simp [f, hj]
    have hcmp : ∀ (j : ℕ) (hj : j < W n),
        ((rgCirc W T hW_pos hW_lt F n hn).evalGate x
            (rgCmpTag F, rgMkCmpTuple F hn v (lexEquiv.symm ⟨j, lt_trans hj (hW_lt n hn2)⟩)) =
              true) ↔
          (T n) % 2 ^ (j + 1) ≤ bitStreamVal f (j + 1) := by
      intro j
      induction j with
      | zero =>
          intro hj
          have hjlt : 0 < n ^ H := lt_trans hj (hW_lt n hn2)
          have hr : lexRank (rgMkCmpTuple F hn v (lexEquiv.symm ⟨0, hjlt⟩) ∘ rgToBit F) = 0 := by
            rw [rgMkCmpTuple_comp_toBit]; change (lexEquiv (lexEquiv.symm _)).val = _
            rw [lexEquiv.apply_symm_apply]
          rw [mod_two_pow_succ, bitStreamVal_succ, bitStreamVal_zero, pow_zero, Nat.mod_one,
            zero_add, zero_add]
          cases htb : (T n).testBit 0 with
          | false =>
              rw [(rgCirc W T hW_pos hW_lt F n hn).evalGate_const x (b := true) (by
                simp [rgCirc, hn2, rgCmpTag, hr, hj, htb])]
              simp
          | true =>
              have hch : ∀ p, (rgCirc W T hW_pos hW_lt F n hn).child
                  (rgCmpTag F, rgMkCmpTuple F hn v (lexEquiv.symm ⟨0, hjlt⟩)) p =
                  ((rgTagEquiv F).symm (.inl (.inl F.outTag)),
                    rgMkCmpTuple F hn v (lexEquiv.symm ⟨0, hjlt⟩)) := fun _ => by
                simp only [rgCirc, hn2, ↓reduceDIte, rgCmpTag, Equiv.apply_symm_apply, hr, hj,
                  htb, ↓reduceIte]
                simp only [rgMkCmpTuple_comp_toFree, rgMkCmpTuple_comp_toBit]
              rw [(rgCirc W T hW_pos hW_lt F n hn).evalGate_and x (by
                simp [rgCirc, hn2, rgCmpTag, hr, hj, htb])]
              simp only [hch, Bool.and_self]
              rw [hbit_eval 0 hjlt]
              cases f 0 <;> simp
      | succ j ih =>
          intro hj
          have hjlt : j + 1 < n ^ H := lt_trans hj (hW_lt n hn2)
          have hr : lexRank (rgMkCmpTuple F hn v (lexEquiv.symm ⟨j + 1, hjlt⟩) ∘ rgToBit F) =
              j + 1 := by
            rw [rgMkCmpTuple_comp_toBit]; change (lexEquiv (lexEquiv.symm _)).val = _
            rw [lexEquiv.apply_symm_apply]
          have hih := ih (by omega)
          have hTlt : T n % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
          have hFlt : bitStreamVal f (j + 1) < 2 ^ (j + 1) := bitStreamVal_lt_two_pow f (j + 1)
          have hch0 : (rgCirc W T hW_pos hW_lt F n hn).child
              (rgCmpTag F, rgMkCmpTuple F hn v (lexEquiv.symm ⟨j + 1, hjlt⟩)) 0 =
              ((rgTagEquiv F).symm (.inl (.inl F.outTag)),
                rgMkCmpTuple F hn v (lexEquiv.symm ⟨j + 1, hjlt⟩)) := by
            simp only [rgCirc, hn2, ↓reduceDIte, rgCmpTag, Equiv.apply_symm_apply, hr, hj,
              Nat.succ_ne_zero, ↓reduceIte]
            simp only [rgMkCmpTuple_comp_toFree, rgMkCmpTuple_comp_toBit]
          have hch1 : (rgCirc W T hW_pos hW_lt F n hn).child
              (rgCmpTag F, rgMkCmpTuple F hn v (lexEquiv.symm ⟨j + 1, hjlt⟩)) 1 =
              (rgCmpTag F, rgMkCmpTuple F hn v (lexEquiv.symm ⟨j, by omega⟩)) := by
            simp [rgCirc, hn2, rgCmpTag, hr, hj, rgMkCmpTuple_comp_toFree,
              show (1 : Fin 2) ≠ 0 by decide]
          rw [mod_two_pow_succ, bitStreamVal_succ]
          cases htb : (T n).testBit (j + 1) with
          | true =>
              rw [(rgCirc W T hW_pos hW_lt F n hn).evalGate_and x (by
                simp [rgCirc, hn2, rgCmpTag, hr, hj, htb])]
              simp only [hch0, hch1, Bool.and_eq_true]
              rw [hbit_eval (j + 1) hjlt, hih]
              cases f (j + 1) <;> simp; omega
          | false =>
              rw [(rgCirc W T hW_pos hW_lt F n hn).evalGate_or x (by
                simp [rgCirc, hn2, rgCmpTag, hr, hj, htb])]
              simp only [hch0, hch1, Bool.or_eq_true]
              rw [hbit_eval (j + 1) hjlt, hih]
              cases f (j + 1) <;> simp; omega
    have hpf : padTuple (d := rgD F) hn v ∘ rgToFree F = v := funext fun i => by
      simp [padTuple_apply, rgToFree, i.isLt]
    have hWpos := hW_pos n hn2
    have hch_root : ∀ p, (rgCirc W T hW_pos hW_lt F n hn).child
        (rgRootTag F, padTuple (d := rgD F) hn v) p =
        (rgCmpTag F, rgMkCmpTuple F hn v (lexEquiv.symm ⟨W n - 1, lt_trans (by omega)
          (hW_lt n hn2)⟩)) :=
      fun _ => by simp [rgCirc, hn2, rgRootTag, hpf]
    rw [(rgCirc W T hW_pos hW_lt F n hn).evalGate_and x (by simp [rgCirc, hn2, rgRootTag])]
    simp only [hch_root, Bool.and_self]
    have hfin := hcmp (W n - 1) (by omega)
    have hsub : W n - 1 + 1 = W n := by omega
    rw [hsub, Nat.mod_eq_of_lt (hT_lt_pow n hn2)] at hfin
    rw [hfin]
    exact ⟨fun h => ⟨hn2, h⟩, fun h => h.2⟩
  · rw [(rgCirc W T hW_pos hW_lt F n hn).evalGate_const x (b := false)
      (by simp [rgCirc, hn2, rgRootTag])]
    simp [hn2]

/-- Given a `UniformBoolNC1MultiFamily (m + H)` computing bit `j` (`0 ≤ lexRank j < W n`) of a
`W n`-bit binary integer, compare it against an FO-definable threshold `T n < 2 ^ W n` in depth
`+ W n + 1` (valid for `2 ≤ n`; outputs `false` for `n = 1`). -/
noncomputable def rippleGeThreshold (_hH : 2 ≤ H)
    (W T : ℕ → ℕ) (W_slope W_const : ℕ)
    (hW_pos : ∀ n, 2 ≤ n → 1 ≤ W n)
    (hW_lt : ∀ n, 2 ≤ n → W n < n ^ H)
    (hW_bound : ∀ n, 2 ≤ n → W n ≤ W_slope * Nat.log 2 n + W_const)
    (hT_lt_pow : ∀ n, 2 ≤ n → T n < 2 ^ W n)
    (hT_lt : ∀ n, 2 ≤ n → T n < n ^ H)
    (isWidthFOM : FOMFormula emptyLanguage (Fin H))
    (hW_isFO : FOMFormula.IsFO isWidthFOM)
    (hW_spec : ∀ n, 2 ≤ n → ∀ w : Fin H → Fin n, isWidthFOM.Realize w ↔ lexRank w = W n)
    (isThreshFOM : FOMFormula emptyLanguage (Fin H))
    (hT_isFO : FOMFormula.IsFO isThreshFOM)
    (hT_spec : ∀ n, 2 ≤ n → ∀ t : Fin H → Fin n, isThreshFOM.Realize t ↔ lexRank t = T n)
    (F : UniformBoolNC1MultiFamily (m + H) P) :
    UniformBoolNC1MultiFamily m (fun n hn x v =>
      2 ≤ n ∧ T n ≤ bitStreamVal (fun i =>
        if hi : i < n ^ H then
          @decide (P n hn x (Fin.append v (lexEquiv.symm ⟨i, hi⟩))) (Classical.propDecidable _)
        else false) (W n)) :=
  { tags := F.tags + 2
    dim := rgD F
    dim_ge := le_trans (Nat.le_add_right m H) (Nat.le_max_right _ _)
    outTag := rgRootTag F
    depthSlope := F.depthSlope + W_slope
    depthConst := F.depthConst + W_const + 1
    circuit := rgCirc W T hW_pos hW_lt F
    depth_le := fun n hn => by
      have hF := F.depth_le n hn
      by_cases hn2 : 2 ≤ n
      · simp only [rgCirc, hn2, ↓reduceDIte]
        have hW := hW_bound n hn2
        rw [Nat.add_mul]; omega
      · simp only [rgCirc, hn2, ↓reduceDIte]
        rw [Nat.add_mul]; omega
    kindFormula := rgKindFormula isWidthFOM isThreshFOM F
    kind_isFO := rg_kind_isFO hW_isFO hT_isFO F
    kind_spec := rg_kind_spec hW_pos hW_lt hT_lt hW_spec hT_spec F
    inputFormula := rgInputFormula F
    input_isFO := fun t => by
      unfold rgInputFormula
      cases rgTagEquiv F t with
      | inl ab => cases ab with
        | inl s => exact FOMFormula.isFO_relabel _ _ (F.input_isFO s)
        | inr _ => exact FOMFormula.isFO_bot
      | inr _ => exact FOMFormula.isFO_bot
    input_spec := rg_input_spec hW_pos hW_lt F
    childFormula := rgChildFormula isWidthFOM isThreshFOM F
    child_isFO := rg_child_isFO hW_isFO hT_isFO F
    child_spec := rg_child_spec hW_pos hW_lt hT_lt hW_spec hT_spec F
    computes := rg_computes hW_pos hW_lt hT_lt_pow F }

end RippleGeThreshold

end UniformBoolNC1MultiFamily

end Papers.arxiv_1704_08705
