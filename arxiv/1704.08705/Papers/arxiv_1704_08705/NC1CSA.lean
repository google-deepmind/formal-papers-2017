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

public import Papers.arxiv_1704_08705.NC1CSACirc

/-!
# DLOGTIME-Uniform `NC¹` 4-to-2 Carry-Save Adder (CSA) Tree (`majCSA`)

Completes the FO-uniform `childFormula` specification and semantic evaluation proof for the
`O(k * log n)`-depth 4-to-2 CSA binary heap, exporting `UniformBoolNC1MultiFamily.majCSA`.
-/

public section

namespace Papers.arxiv_1704_08705

open Cslib.Logic.FO.Ordered (lexEquiv lexRank)

namespace UniformBoolNC1MultiFamily

section MajCSA

variable {m k : ℕ} {P : ∀ n, 0 < n → (Fin n → Bool) → (Fin (m + k) → Fin n) → Prop}

/-! #### FO-uniform `childFormula` for `majCSA` -/

private noncomputable def csaEqFreeFOM (F : UniformBoolNC1MultiFamily (m + k) P) :
    FOMFormula emptyLanguage (Fin (csaD F) ⊕ Fin (csaD F)) :=
  FOMFormula.iAnd fun i : Fin m => FOMFormula.eq (.inl (csaToFree F i)) (.inr (csaToFree F i))

private noncomputable def csaEqBitFOM (F : UniformBoolNC1MultiFamily (m + k) P) :
    FOMFormula emptyLanguage (Fin (csaD F) ⊕ Fin (csaD F)) :=
  FOMFormula.iAnd fun i : Fin (csaH k) =>
    FOMFormula.eq (.inl (csaToBit F i)) (.inr (csaToBit F i))

private noncomputable def csaEqHeapFOM (F : UniformBoolNC1MultiFamily (m + k) P) :
    FOMFormula emptyLanguage (Fin (csaD F) ⊕ Fin (csaD F)) :=
  FOMFormula.iAnd fun i : Fin (csaH k) =>
    FOMFormula.eq (.inl (csaToHeap F i)) (.inr (csaToHeap F i))

private noncomputable def csaEqSelfFOM (F : UniformBoolNC1MultiFamily (m + k) P) :
    FOMFormula emptyLanguage (Fin (csaD F) ⊕ Fin (csaD F)) :=
  FOMFormula.iAnd fun i : Fin (csaD F) => FOMFormula.eq (.inl i) (.inr i)

private noncomputable def csaSameTupleFOM (F : UniformBoolNC1MultiFamily (m + k) P) :
    FOMFormula emptyLanguage (Fin (csaD F) ⊕ Fin (csaD F)) :=
  FOMFormula.and (csaEqFreeFOM F) (FOMFormula.and (csaEqBitFOM F)
    (FOMFormula.and (csaEqHeapFOM F) ((isZeroTailFOM (m + 2 * csaH k) (csaD F)).relabel Sum.inr)))

private noncomputable def csaPredBitTupleFOM (F : UniformBoolNC1MultiFamily (m + k) P) :
    FOMFormula emptyLanguage (Fin (csaD F) ⊕ Fin (csaD F)) :=
  FOMFormula.and (csaEqFreeFOM F)
    (FOMFormula.and
      ((tupleSuccFOM (csaH k)).relabel
        (Sum.elim ((Sum.inr : Fin (csaD F) → Fin (csaD F) ⊕ Fin (csaD F)) ∘ csaToBit F)
          ((Sum.inl : Fin (csaD F) → Fin (csaD F) ⊕ Fin (csaD F)) ∘ csaToBit F)))
      (FOMFormula.and (csaEqHeapFOM F)
        ((isZeroTailFOM (m + 2 * csaH k) (csaD F)).relabel Sum.inr)))

private noncomputable def csaDblHeapTupleFOM (F : UniformBoolNC1MultiFamily (m + k) P)
    (addOne : Bool) : FOMFormula emptyLanguage (Fin (csaD F) ⊕ Fin (csaD F)) :=
  FOMFormula.and (csaEqFreeFOM F)
    (FOMFormula.and (csaEqBitFOM F)
      (FOMFormula.and
        ((tupleDoubleAddFOM (csaH k) addOne).relabel (Sum.map (csaToHeap F) (csaToHeap F)))
        ((isZeroTailFOM (m + 2 * csaH k) (csaD F)).relabel Sum.inr)))

private noncomputable def csaChildFormula (F : UniformBoolNC1MultiFamily (m + k) P)
    (t₁ t₂ : Fin (F.tags + 24)) (p : Fin 2) :
    FOMFormula emptyLanguage (Fin (csaD F) ⊕ Fin (csaD F)) :=
  let hGe2 := isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (csaD F) ⊕ Fin (csaD F))
  let hLtW := (csaLtWFOM k).relabel
    ((Sum.inl : Fin (csaD F) → Fin (csaD F) ⊕ Fin (csaD F)) ∘ csaToBit F)
  let hInt := (csaInternalFOM k).relabel
    ((Sum.inl : Fin (csaD F) → Fin (csaD F) ⊕ Fin (csaD F)) ∘ csaToHeap F)
  let hZ := (tupleIsZeroFOM (csaH k)).relabel
    ((Sum.inl : Fin (csaD F) → Fin (csaD F) ⊕ Fin (csaD F)) ∘ csaToBit F)
  match csaTagEquiv F t₁, csaTagEquiv F t₂ with
  | .inl s₁, .inl s₂ =>
      FOMFormula.and ((F.childFormula s₁ s₂ p).relabel (Sum.map (csaToOld F) (csaToOld F)))
        ((isZeroTailFOM F.dim (csaD F)).relabel Sum.inr)
  | .inr (.out false), .inl s₂ =>
      if s₂ = F.outTag then
        FOMFormula.and hGe2 (FOMFormula.and hZ (FOMFormula.and (csaEqFreeFOM F)
          (FOMFormula.and
            ((csaValidLeafCoordFOM k).relabel
              (Sum.elim ((Sum.inl : Fin (csaD F) → Fin (csaD F) ⊕ Fin (csaD F)) ∘ csaToHeap F)
                (fun i : Fin k => .inr ⟨m + i.val,
                  lt_of_lt_of_le (by rw [csaH_eq]; omega)
                    (Nat.le_max_right F.dim (m + 2 * csaH k))⟩)))
            ((isZeroTailFOM (m + k) (csaD F)).relabel Sum.inr))))
      else .bot
  | .inr (.out isC), .inr (.fa true q₂) =>
      if isC then
        if q₂ = 5 then
          FOMFormula.and hGe2 (FOMFormula.and hLtW (FOMFormula.and hInt
            (FOMFormula.and (FOMFormula.not hZ) (csaPredBitTupleFOM F))))
        else .bot
      else
        if q₂ = 9 then
          FOMFormula.and hGe2 (FOMFormula.and hLtW (FOMFormula.and hInt (csaSameTupleFOM F)))
        else .bot
  | .inr (.out isC), .inr (.out isC₂) =>
      if isC = isC₂ then
        FOMFormula.and (FOMFormula.not ((csaOutActFOM F isC).relabel Sum.inl)) (csaEqSelfFOM F)
      else .bot
  | .inr (.fa stage2 q₁), .inr c₂ =>
      let act := (csaFaActFOM F).relabel Sum.inl
      let stepSelf := if c₂ = .fa stage2 q₁ then
        FOMFormula.and (FOMFormula.not act) (csaEqSelfFOM F)
      else .bot
      let stepAct :=
        if stage2 then
          match faChild q₁ p, c₂ with
          | .inA, .fa false q' =>
              if q' = 9 then FOMFormula.and act (csaSameTupleFOM F) else .bot
          | .inB, .out true => FOMFormula.and act (csaDblHeapTupleFOM F true)
          | .inC, .zero => FOMFormula.and act (FOMFormula.and hZ (csaSameTupleFOM F))
          | .inC, .fa false q' =>
              if q' = 5 then FOMFormula.and act (FOMFormula.and (FOMFormula.not hZ)
                (csaPredBitTupleFOM F))
              else .bot
          | .internal q', .fa true q'' =>
              if q'' = q' then FOMFormula.and act (csaSameTupleFOM F) else .bot
          | _, _ => .bot
        else
          match faChild q₁ p, c₂ with
          | .inA, .out false => FOMFormula.and act (csaDblHeapTupleFOM F false)
          | .inB, .out true => FOMFormula.and act (csaDblHeapTupleFOM F false)
          | .inC, .out false => FOMFormula.and act (csaDblHeapTupleFOM F true)
          | .internal q', .fa false q'' =>
              if q'' = q' then FOMFormula.and act (csaSameTupleFOM F) else .bot
          | _, _ => .bot
      FOMFormula.or stepAct stepSelf
  | .inr .zero, .inr .zero => csaEqSelfFOM F
  | .inr .root, .inr (.out isC) =>
      FOMFormula.and hGe2 (FOMFormula.and hLtW
        (FOMFormula.and
          (if isC then FOMFormula.isOne (.inl (csaSelIdx F))
           else FOMFormula.isZero (.inl (csaSelIdx F)))
          (FOMFormula.and (csaEqFreeFOM F) (FOMFormula.and (csaEqBitFOM F)
            (FOMFormula.and
              ((isOneTupleFOM (csaH k) (by rw [csaH_eq]; omega)).relabel
                ((Sum.inr : Fin (csaD F) → Fin (csaD F) ⊕ Fin (csaD F)) ∘ csaToHeap F))
              ((isZeroTailFOM (m + 2 * csaH k) (csaD F)).relabel Sum.inr))))))
  | .inr .root, .inr .root =>
      FOMFormula.and (FOMFormula.not ((csaRootActFOM F).relabel Sum.inl)) (csaEqSelfFOM F)
  | _, _ => .bot

private theorem csa_child_isFO (F : UniformBoolNC1MultiFamily (m + k) P)
    (t₁ t₂ : Fin (F.tags + 24)) (p : Fin 2) :
    FOMFormula.IsFO (csaChildFormula F t₁ t₂ p) := by
  have hEqF : FOMFormula.IsFO (csaEqFreeFOM F) :=
    FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _
  have hEqB : FOMFormula.IsFO (csaEqBitFOM F) :=
    FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _
  have hEqH : FOMFormula.IsFO (csaEqHeapFOM F) :=
    FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _
  have hEqS : FOMFormula.IsFO (csaEqSelfFOM F) :=
    FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _
  have hSame : FOMFormula.IsFO (csaSameTupleFOM F) :=
    ⟨hEqF, ⟨hEqB, ⟨hEqH, FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM _ _)⟩⟩⟩
  have hPred : FOMFormula.IsFO (csaPredBitTupleFOM F) :=
    ⟨hEqF, ⟨FOMFormula.isFO_relabel _ _ (isFO_tupleSuccFOM _),
      ⟨hEqH, FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM _ _)⟩⟩⟩
  have hDbl : ∀ b, FOMFormula.IsFO (csaDblHeapTupleFOM F b) := fun b =>
    ⟨hEqF, ⟨hEqB, ⟨FOMFormula.isFO_relabel _ _ (isFO_tupleDoubleAddFOM _ b),
      FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM _ _)⟩⟩⟩
  have hG : FOMFormula.IsFO
      (isGeTwoFOM.relabel (Fin.elim0 : Fin 0 → Fin (csaD F) ⊕ Fin (csaD F))) :=
    FOMFormula.isFO_relabel _ _ isFO_isGeTwoFOM
  have hL : FOMFormula.IsFO
      ((csaLtWFOM k).relabel ((Sum.inl : Fin (csaD F) → Fin (csaD F) ⊕ Fin (csaD F)) ∘
        csaToBit F)) :=
    FOMFormula.isFO_relabel _ _ (isFO_csaLtWFOM k)
  have hI : FOMFormula.IsFO
      ((csaInternalFOM k).relabel ((Sum.inl : Fin (csaD F) → Fin (csaD F) ⊕ Fin (csaD F)) ∘
        csaToHeap F)) :=
    FOMFormula.isFO_relabel _ _ (isFO_csaInternalFOM k)
  have hZ : FOMFormula.IsFO
      ((tupleIsZeroFOM (csaH k)).relabel ((Sum.inl : Fin (csaD F) → Fin (csaD F) ⊕ Fin (csaD F)) ∘
        csaToBit F)) :=
    FOMFormula.isFO_relabel _ _ (isFO_tupleIsZeroFOM _)
  have hFA : FOMFormula.IsFO
      ((csaFaActFOM F).relabel (Sum.inl : Fin (csaD F) → Fin (csaD F) ⊕ Fin (csaD F))) :=
    FOMFormula.isFO_relabel _ _ (isFO_csaFaActFOM F)
  unfold csaChildFormula
  cases csaTagEquiv F t₁ with
  | inl s₁ => cases csaTagEquiv F t₂ with
    | inl s₂ =>
        exact ⟨FOMFormula.isFO_relabel _ _ (F.child_isFO s₁ s₂ p),
          FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM _ _)⟩
    | inr _ => exact FOMFormula.isFO_bot
  | inr c₁ => cases c₁ with
    | out isC => cases isC with
      | true => cases csaTagEquiv F t₂ with
        | inl _ => exact FOMFormula.isFO_bot
        | inr c₂ => cases c₂ with
          | out isC₂ =>
              dsimp only; split_ifs
              · exact ⟨FOMFormula.isFO_relabel _ _ (isFO_csaOutActFOM F true), hEqS⟩
              · exact FOMFormula.isFO_bot
          | fa stage2 q₂ => cases stage2 with
            | false => exact FOMFormula.isFO_bot
            | true =>
                simp only [↓reduceIte]; split_ifs
                · exact ⟨hG, ⟨hL, ⟨hI, ⟨hZ, hPred⟩⟩⟩⟩
                · exact FOMFormula.isFO_bot
          | zero | root => exact FOMFormula.isFO_bot
      | false => cases csaTagEquiv F t₂ with
        | inl s₂ =>
            dsimp only; split_ifs
            · exact ⟨hG, ⟨hZ, ⟨hEqF, ⟨FOMFormula.isFO_relabel _ _ (isFO_csaValidLeafCoordFOM k),
                FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM _ _)⟩⟩⟩⟩
            · exact FOMFormula.isFO_bot
        | inr c₂ => cases c₂ with
          | out isC₂ =>
              dsimp only; split_ifs
              · exact ⟨FOMFormula.isFO_relabel _ _ (isFO_csaOutActFOM F false), hEqS⟩
              · exact FOMFormula.isFO_bot
          | fa stage2 q₂ => cases stage2 with
            | false => exact FOMFormula.isFO_bot
            | true =>
                simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs
                · exact ⟨hG, ⟨hL, ⟨hI, hSame⟩⟩⟩
                · exact FOMFormula.isFO_bot
          | zero | root => exact FOMFormula.isFO_bot
    | fa stage2 q₁ => cases csaTagEquiv F t₂ with
      | inl _ => exact FOMFormula.isFO_bot
      | inr c₂ =>
          refine ⟨?_, ?_⟩
          · cases stage2 with
            | true =>
                simp only [↓reduceIte]
                cases faChild q₁ p <;>
                  (cases c₂ with
                    | out b =>
                        cases b <;> first | exact FOMFormula.isFO_bot | exact ⟨hFA, hDbl _⟩
                    | fa s q =>
                        cases s <;>
                          first
                          | exact FOMFormula.isFO_bot
                          | (dsimp only; split_ifs <;>
                              first | exact ⟨hFA, hSame⟩ | exact ⟨hFA, ⟨hZ, hPred⟩⟩ |
                                exact FOMFormula.isFO_bot)
                    | zero => first | exact FOMFormula.isFO_bot | exact ⟨hFA, ⟨hZ, hSame⟩⟩
                    | root => exact FOMFormula.isFO_bot)
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases faChild q₁ p <;>
                  (cases c₂ with
                    | out b =>
                        cases b <;> first | exact FOMFormula.isFO_bot | exact ⟨hFA, hDbl _⟩
                    | fa s q =>
                        cases s <;>
                          first
                          | exact FOMFormula.isFO_bot
                          | (dsimp only; split_ifs <;>
                              first | exact ⟨hFA, hSame⟩ | exact FOMFormula.isFO_bot)
                    | zero => exact FOMFormula.isFO_bot
                    | root => exact FOMFormula.isFO_bot)
          · split_ifs
            · exact ⟨hFA, hEqS⟩
            · exact FOMFormula.isFO_bot
    | zero => cases csaTagEquiv F t₂ with
      | inl _ => exact FOMFormula.isFO_bot
      | inr c₂ => cases c₂ with
        | zero => exact hEqS
        | _ => exact FOMFormula.isFO_bot
    | root => cases csaTagEquiv F t₂ with
      | inl _ => exact FOMFormula.isFO_bot
      | inr c₂ => cases c₂ with
        | out isC =>
            refine ⟨hG, ⟨hL, ⟨?_, ⟨hEqF, ⟨hEqB,
              ⟨FOMFormula.isFO_relabel _ _ (isFO_isOneTupleFOM _ _),
                FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM _ _)⟩⟩⟩⟩⟩⟩
            cases isC <;> simp
        | root => exact ⟨FOMFormula.isFO_relabel _ _ (isFO_csaRootActFOM F), hEqS⟩
        | _ => exact FOMFormula.isFO_bot

/-! #### Tuple-matching helpers and `csa_child_spec` -/

private theorem realize_csaSameTupleFOM (F : UniformBoolNC1MultiFamily (m + k) P)
    {n : ℕ} (hn : 0 < n) (u₁ u₂ : Fin (csaD F) → Fin n) :
    (csaSameTupleFOM F).Realize (Sum.elim u₁ u₂) ↔
      csaMkTuple F hn (u₁ ∘ csaToFree F) (u₁ ∘ csaToBit F) (u₁ ∘ csaToHeap F) = u₂ := by
  simp only [csaSameTupleFOM, csaEqFreeFOM, csaEqBitFOM, csaEqHeapFOM, FOMFormula.realize_and,
    FOMFormula.realize_iAnd, FOMFormula.realize_eq, FOMFormula.realize_relabel,
    realize_isZeroTailFOM, Sum.elim_inl, Sum.elim_inr, csaMkTuple_eq_iff F hn]
  rfl

private theorem realize_csaPredBitTupleFOM (F : UniformBoolNC1MultiFamily (m + k) P)
    {n : ℕ} (hn : 0 < n) (u₁ u₂ : Fin (csaD F) → Fin n)
    (hj0 : lexRank (u₁ ∘ csaToBit F) ≠ 0) (hjlt : lexRank (u₁ ∘ csaToBit F) - 1 < n ^ csaH k) :
    (csaPredBitTupleFOM F).Realize (Sum.elim u₁ u₂) ↔
      csaMkTuple F hn (u₁ ∘ csaToFree F)
        (lexEquiv.symm ⟨lexRank (u₁ ∘ csaToBit F) - 1, hjlt⟩) (u₁ ∘ csaToHeap F) = u₂ := by
  have cS : (Sum.elim u₁ u₂ ∘
      Sum.elim ((Sum.inr : Fin (csaD F) → Fin (csaD F) ⊕ Fin (csaD F)) ∘ csaToBit F)
        ((Sum.inl : Fin (csaD F) → Fin (csaD F) ⊕ Fin (csaD F)) ∘ csaToBit F)) =
      Sum.elim (u₂ ∘ csaToBit F) (u₁ ∘ csaToBit F) := by funext z; cases z <;> rfl
  simp only [csaPredBitTupleFOM, csaEqFreeFOM, csaEqHeapFOM, FOMFormula.realize_and,
    FOMFormula.realize_iAnd, FOMFormula.realize_eq, FOMFormula.realize_relabel, cS,
    realize_tupleSuccFOM, realize_isZeroTailFOM, Sum.elim_inl, Sum.elim_inr,
    csaMkTuple_eq_iff F hn]
  constructor
  · rintro ⟨hf, hsucc, hh, ht⟩
    refine ⟨hf, fun i => ?_, hh, ht⟩
    have heq : lexEquiv.symm ⟨lexRank (u₁ ∘ csaToBit F) - 1, hjlt⟩ = u₂ ∘ csaToBit F :=
      lexEquiv.injective (Fin.ext (by
        change (lexEquiv (lexEquiv.symm _)).val = lexRank (u₂ ∘ csaToBit F)
        rw [lexEquiv.apply_symm_apply]; dsimp only; omega))
    exact congrFun heq i
  · rintro ⟨hf, hb, hh, ht⟩
    refine ⟨hf, ?_, hh, ht⟩
    have heq : u₂ ∘ csaToBit F = lexEquiv.symm ⟨lexRank (u₁ ∘ csaToBit F) - 1, hjlt⟩ :=
      funext fun i => (hb i).symm
    rw [heq]
    have hr : lexRank (lexEquiv.symm ⟨lexRank (u₁ ∘ csaToBit F) - 1, hjlt⟩ :
        Fin (csaH k) → Fin n) = lexRank (u₁ ∘ csaToBit F) - 1 := by
      change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
    omega

private theorem realize_csaDblHeapTupleFOM (F : UniformBoolNC1MultiFamily (m + k) P)
    {n : ℕ} (hn2 : 2 ≤ n) (addOne : Bool) (u₁ u₂ : Fin (csaD F) → Fin n)
    (h2lt : 2 * lexRank (u₁ ∘ csaToHeap F) + (if addOne then 1 else 0) < n ^ csaH k) :
    (csaDblHeapTupleFOM F addOne).Realize (Sum.elim u₁ u₂) ↔
      csaMkTuple F (by omega) (u₁ ∘ csaToFree F) (u₁ ∘ csaToBit F)
        (lexEquiv.symm ⟨2 * lexRank (u₁ ∘ csaToHeap F) + (if addOne then 1 else 0), h2lt⟩) =
        u₂ := by
  have cH : (Sum.elim u₁ u₂ ∘ Sum.map (csaToHeap F) (csaToHeap F)) =
      Sum.elim (u₁ ∘ csaToHeap F) (u₂ ∘ csaToHeap F) := by funext z; cases z <;> rfl
  simp only [csaDblHeapTupleFOM, csaEqFreeFOM, csaEqBitFOM, FOMFormula.realize_and,
    FOMFormula.realize_iAnd, FOMFormula.realize_eq, FOMFormula.realize_relabel, cH,
    realize_tupleDoubleAddFOM hn2 (H := csaH k) (by rw [csaH_eq]; omega), realize_isZeroTailFOM,
    Sum.elim_inl, Sum.elim_inr, csaMkTuple_eq_iff F (by omega : 0 < n)]
  constructor
  · rintro ⟨hf, hb, h2r, ht⟩
    refine ⟨hf, hb, fun i => ?_, ht⟩
    have heq : lexEquiv.symm ⟨2 * lexRank (u₁ ∘ csaToHeap F) + (if addOne then 1 else 0), h2lt⟩ =
        u₂ ∘ csaToHeap F :=
      lexEquiv.injective (Fin.ext (by
        change (lexEquiv (lexEquiv.symm _)).val = lexRank (u₂ ∘ csaToHeap F)
        rw [lexEquiv.apply_symm_apply]; exact h2r.symm))
    exact congrFun heq i
  · rintro ⟨hf, hb, hh, ht⟩
    refine ⟨hf, hb, ?_, ht⟩
    have heq : u₂ ∘ csaToHeap F =
        lexEquiv.symm ⟨2 * lexRank (u₁ ∘ csaToHeap F) + (if addOne then 1 else 0), h2lt⟩ :=
      funext fun i => (hh i).symm
    rw [heq]; change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]

private theorem realize_csaEqSelfFOM (F : UniformBoolNC1MultiFamily (m + k) P)
    {n : ℕ} (u₁ u₂ : Fin (csaD F) → Fin n) :
    (csaEqSelfFOM F).Realize (Sum.elim u₁ u₂) ↔ u₁ = u₂ := by
  simp only [csaEqSelfFOM, FOMFormula.realize_iAnd, FOMFormula.realize_eq,
    Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

private theorem csa_child_spec_out (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    (n : ℕ) (hn : 0 < n) (isC : Bool) (t₁ t₂ : Fin (F.tags + 24)) (p : Fin 2)
    (u₁ u₂ : Fin (csaD F) → Fin n) (h1 : csaTagEquiv F t₁ = .inr (.out isC)) :
    (csaCirc hk F n hn).child (t₁, u₁) p = (t₂, u₂) ↔
      FOMFormula.Realize (csaChildFormula F t₁ t₂ p) (Sum.elim u₁ u₂) := by
  have cL : (Sum.elim u₁ u₂ ∘ (Sum.inl : Fin (csaD F) → Fin (csaD F) ⊕ Fin (csaD F))) = u₁ := by
    funext i; rfl
  have cLB : (Sum.elim u₁ u₂ ∘ ((Sum.inl : Fin (csaD F) → Fin (csaD F) ⊕ Fin (csaD F)) ∘
      csaToBit F)) = u₁ ∘ csaToBit F := by funext i; rfl
  have cLH : (Sum.elim u₁ u₂ ∘ ((Sum.inl : Fin (csaD F) → Fin (csaD F) ⊕ Fin (csaD F)) ∘
      csaToHeap F)) = u₁ ∘ csaToHeap F := by funext i; rfl
  unfold csaChildFormula; simp only [h1]
  cases h2 : csaTagEquiv F t₂ with
  | inl s₂ =>
      have hne_self : t₁ ≠ t₂ := fun h => by
        have := congrArg (csaTagEquiv F) h; simp [h1, h2] at this
      have hne_fa : ∀ s q, csaTag F (.fa s q) ≠ t₂ := fun s q h => by
        have := congrArg (csaTagEquiv F) h; simp [csaTagEquiv_csaTag, h2] at this
      cases isC with
      | true =>
          simp only [FOMFormula.realize_bot, iff_false]
          by_cases hn2 : 2 ≤ n
          · rw [csaCirc_child_ge2 hk F hn hn2]
            simp only [h1, Bool.not_true, Bool.false_eq_true, false_and, ↓reduceDIte]
            split_ifs <;> simp [hne_self, hne_fa]
          · rw [csaCirc_child_n1 hk F hn hn2]; simp [h1, hne_self]
      | false =>
          by_cases hn2 : 2 ≤ n
          · rw [csaCirc_child_ge2 hk F hn hn2]; simp only [h1]
            by_cases hs : s₂ = F.outTag
            · subst hs
              have htag : (csaTagEquiv F).symm (.inl F.outTag) = t₂ :=
                (csaTagEquiv F).injective (by simp [h2])
              have cLeaf : (Sum.elim u₁ u₂ ∘
                  Sum.elim ((Sum.inl : Fin (csaD F) → Fin (csaD F) ⊕ Fin (csaD F)) ∘ csaToHeap F)
                    (fun i : Fin k => .inr ⟨m + i.val,
                      lt_of_lt_of_le (by rw [csaH_eq]; omega)
                        (Nat.le_max_right F.dim (m + 2 * csaH k))⟩)) =
                  Sum.elim (u₁ ∘ csaToHeap F) (fun i : Fin k => u₂ ⟨m + i.val,
                    lt_of_lt_of_le (by rw [csaH_eq]; omega)
                      (Nat.le_max_right F.dim (m + 2 * csaH k))⟩) := by
                funext z; cases z <;> rfl
              simp only [↓reduceIte, FOMFormula.realize_and, FOMFormula.realize_relabel,
                realize_isGeTwoFOM hn, hn2, true_and, cLB, realize_tupleIsZeroFOM hn,
                csaEqFreeFOM, FOMFormula.realize_iAnd, FOMFormula.realize_eq, cLeaf,
                realize_csaValidLeafCoordFOM hn2 hk, realize_isZeroTailFOM,
                Sum.elim_inl, Sum.elim_inr]
              by_cases hj : lexRank (u₁ ∘ csaToBit F) < k * bitWidth n + 1
              · by_cases hr : 1 ≤ lexRank (u₁ ∘ csaToHeap F) ∧
                    lexRank (u₁ ∘ csaToHeap F) < 2 ^ (k * bitWidth n)
                · simp only [hj, hr, and_self, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte,
                    Prod.mk.injEq, hne_fa, false_and, false_iff]
                  rintro ⟨_, _, ⟨hlo, _, _⟩, _⟩; omega
                · by_cases hl : 2 ^ (k * bitWidth n) ≤ lexRank (u₁ ∘ csaToHeap F) ∧
                      lexRank (u₁ ∘ csaToHeap F) < 2 ^ (k * bitWidth n + 1)
                  · by_cases hv : (!false) ∧ lexRank (u₁ ∘ csaToBit F) = 0 ∧
                        validLeaf n k (lexRank (u₁ ∘ csaToHeap F) - 2 ^ (k * bitWidth n))
                    · simp only [hj, hr, hl, and_self, ↓reduceDIte]
                      simp only [hv, and_self, ↓reduceDIte, Prod.mk.injEq, htag, true_and]
                      constructor
                      · intro hu
                        refine ⟨fun i => ?_, fun i => ?_, fun i hi => by
                          rw [← hu]; simp [padTuple_apply, Nat.not_lt.mpr hi]⟩
                        · have hci := congrFun hu (csaToFree F i)
                          simp only [padTuple_apply, csaToFree_val,
                            show i.val < m + k by omega, ↓reduceDIte] at hci
                          have : (⟨i.val, by omega⟩ : Fin (m + k)) = Fin.castAdd k i := rfl
                          rw [this, Fin.append_left] at hci; exact hci
                        · have hci := congrFun hu ⟨m + i.val,
                            lt_of_lt_of_le (by rw [csaH_eq]; omega)
                              (Nat.le_max_right F.dim (m + 2 * csaH k))⟩
                          simp only [padTuple_apply, show m + i.val < m + k by omega,
                            ↓reduceDIte] at hci
                          have : (⟨m + i.val, by omega⟩ : Fin (m + k)) = Fin.natAdd m i := rfl
                          rw [this, Fin.append_right] at hci; rw [← hci]; rfl
                      · rintro ⟨hf, hxs, htail⟩
                        funext i
                        by_cases hi : i.val < m + k
                        · simp only [padTuple_apply, hi, ↓reduceDIte]
                          by_cases him : i.val < m
                          · have : (⟨i.val, hi⟩ : Fin (m + k)) = Fin.castAdd k ⟨i.val, him⟩ := rfl
                            rw [this, Fin.append_left]; exact hf ⟨i.val, him⟩
                          · have : (⟨i.val, hi⟩ : Fin (m + k)) = Fin.natAdd m ⟨i.val - m, by omega⟩
                                := Fin.ext (by dsimp; omega)
                            rw [this, Fin.append_right]
                            have hxi := hxs ⟨i.val - m, by omega⟩
                            have hi' : (⟨m + (i.val - m),
                                lt_of_lt_of_le (by rw [csaH_eq]; omega)
                                  (Nat.le_max_right F.dim (m + 2 * csaH k))⟩
                                : Fin (csaD F)) = i := Fin.ext (by dsimp; omega)
                            rw [hi'] at hxi; exact Fin.ext hxi.symm
                        · simp only [padTuple_apply, hi, ↓reduceDIte]
                          exact Fin.ext (htail i (Nat.le_of_not_lt hi)).symm
                    · simp only [hj, hr, hl, hv, and_self, ↓reduceDIte, Prod.mk.injEq, hne_self,
                        false_and, false_iff]
                      rintro ⟨hj0, _, ⟨hlo, hhi, hxs⟩, _⟩
                      exact hv ⟨rfl, hj0, fun i => by rw [← hxs i]; exact (u₂ _).isLt⟩
                  · simp only [hj, hr, hl, ↓reduceDIte, Prod.mk.injEq, hne_self,
                      false_and, false_iff]
                    rintro ⟨_, _, ⟨hlo, hhi, _⟩, _⟩; exact hl ⟨hlo, hhi⟩
              · simp only [hj, ↓reduceDIte, Prod.mk.injEq, hne_self, false_and, false_iff]
                rintro ⟨hj0, _, _, _⟩; omega
            · simp only [hs, ↓reduceIte, FOMFormula.realize_bot, iff_false]
              have hne_out : (csaTagEquiv F).symm (.inl F.outTag) ≠ t₂ := fun h => by
                have := congrArg (csaTagEquiv F) h; simp [h2, Ne.symm hs] at this
              split_ifs <;> simp [hne_self, hne_fa, hne_out]
          · rw [csaCirc_child_n1 hk F hn hn2]
            simp only [h1, Prod.mk.injEq, hne_self, false_and, false_iff]
            split_ifs <;> simp [FOMFormula.realize_and, FOMFormula.realize_relabel,
              realize_isGeTwoFOM hn, hn2]
  | inr c₂ =>
      have hne_old : (csaTagEquiv F).symm (.inl F.outTag) ≠ t₂ := fun h => by
        have := congrArg (csaTagEquiv F) h; simp [h2] at this
      have ht_eq : ∀ c, csaTag F c = t₂ ↔ c = c₂ := fun c =>
        ⟨fun h => by
          have := congrArg (csaTagEquiv F) h; simp only [csaTagEquiv_csaTag, h2] at this
          injection this,
         fun h => (csaTagEquiv F).injective (by simp [csaTagEquiv_csaTag, h, h2])⟩
      have ht12 : t₁ = t₂ ↔ CSATag.out isC = c₂ :=
        ⟨fun h => by
          have := congrArg (csaTagEquiv F) h; simp only [h1, h2] at this; injection this,
         fun h => (csaTagEquiv F).injective (by simp [h1, h2, h])⟩
      cases c₂ with
      | out isC₂ =>
          have hact := realize_csaOutActFOM hk F hn isC u₁
          have hinact : ((csaCirc hk F n hn).child (t₁, u₁) p = (t₂, u₂)) ↔
              (¬ (csaOutActFOM F isC).Realize u₁ ∧ isC = isC₂ ∧ u₁ = u₂) := by
            rw [hact]
            by_cases hn2 : 2 ≤ n
            · rw [csaCirc_child_ge2 hk F hn hn2]; simp only [h1, hn2, true_and]
              by_cases hj : lexRank (u₁ ∘ csaToBit F) < k * bitWidth n + 1
              · simp only [hj, ↓reduceDIte, true_and]
                by_cases hr : 1 ≤ lexRank (u₁ ∘ csaToHeap F) ∧
                    lexRank (u₁ ∘ csaToHeap F) < 2 ^ (k * bitWidth n)
                · cases isC with
                  | true =>
                      by_cases hj0 : lexRank (u₁ ∘ csaToBit F) = 0
                      · simp only [hr, and_self, hj0, ↓reduceDIte, ↓reduceIte, ne_eq, not_not,
                          true_and, Prod.mk.injEq, ht12, CSATag.out.injEq]
                      · simp only [hr, and_self, hj0, ↓reduceDIte, ↓reduceIte, ne_eq,
                          not_false_eq_true, not_true_eq_false, false_and, Prod.mk.injEq, ht_eq,
                          reduceCtorEq]
                  | false =>
                      simp only [hr, and_self, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte,
                        true_or, not_true_eq_false, false_and, Prod.mk.injEq, ht_eq, reduceCtorEq]
                · cases isC with
                  | true =>
                      simp only [hr, ↓reduceDIte, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
                        false_and]
                      have hna : ¬ (1 ≤ lexRank (u₁ ∘ csaToHeap F) ∧
                          lexRank (u₁ ∘ csaToHeap F) < 2 ^ (k * bitWidth n) ∧
                          lexRank (u₁ ∘ csaToBit F) ≠ 0) := fun ⟨h1', h2', _⟩ => hr ⟨h1', h2'⟩
                      simp only [hna, not_false_eq_true, true_and]
                      split_ifs <;> simp only [Prod.mk.injEq, ht12, CSATag.out.injEq]
                  | false =>
                      simp only [hr, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, false_or]
                      by_cases hl : 2 ^ (k * bitWidth n) ≤ lexRank (u₁ ∘ csaToHeap F) ∧
                          lexRank (u₁ ∘ csaToHeap F) < 2 ^ (k * bitWidth n + 1)
                      · by_cases hv : (!false) ∧ lexRank (u₁ ∘ csaToBit F) = 0 ∧
                            validLeaf n k (lexRank (u₁ ∘ csaToHeap F) - 2 ^ (k * bitWidth n))
                        · simp only [hl, and_self, ↓reduceDIte]
                          simp only [hv, and_self, ↓reduceDIte, Prod.mk.injEq, hne_old, false_and,
                            not_true_eq_false]
                        · simp only [hl, and_self, ↓reduceDIte]
                          simp only [hv, ↓reduceDIte, Prod.mk.injEq, ht12, CSATag.out.injEq]
                          have hna : ¬ (lexRank (u₁ ∘ csaToBit F) = 0 ∧
                              validLeaf n k (lexRank (u₁ ∘ csaToHeap F) - 2 ^ (k * bitWidth n))) :=
                            fun ⟨h0, hvl⟩ => hv ⟨rfl, h0, hvl⟩
                          simp only [true_and, hna, not_false_eq_true]
                      · simp only [hl, ↓reduceDIte, Prod.mk.injEq, ht12, CSATag.out.injEq]
                        have hna : ¬ (lexRank (u₁ ∘ csaToBit F) = 0 ∧
                            2 ^ (k * bitWidth n) ≤ lexRank (u₁ ∘ csaToHeap F) ∧
                            lexRank (u₁ ∘ csaToHeap F) < 2 ^ (k * bitWidth n + 1) ∧
                            validLeaf n k (lexRank (u₁ ∘ csaToHeap F) - 2 ^ (k * bitWidth n))) :=
                          fun ⟨_, h1', h2', _⟩ => hl ⟨h1', h2'⟩
                        simp only [hna, not_false_eq_true, true_and]
              · simp [hj, Prod.mk.injEq, ht12]
            · rw [csaCirc_child_n1 hk F hn hn2]; simp only [h1]
              simp [Prod.mk.injEq, ht12, hn2]
          rw [hinact]
          by_cases heq : isC = isC₂
          · simp only [heq, ↓reduceIte, true_and, FOMFormula.realize_and, FOMFormula.realize_not,
              FOMFormula.realize_relabel, cL, realize_csaEqSelfFOM]
          · simp [heq]
      | fa stage2 q₂ => cases stage2 with
        | false =>
            simp only [FOMFormula.realize_bot, iff_false]
            by_cases hn2 : 2 ≤ n
            · rw [csaCirc_child_ge2 hk F hn hn2]; simp only [h1]
              split_ifs <;> simp [Prod.mk.injEq, ht_eq, ht12, hne_old]
            · rw [csaCirc_child_n1 hk F hn hn2]; simp [h1, Prod.mk.injEq, ht12]
        | true =>
            by_cases hn2 : 2 ≤ n
            · rw [csaCirc_child_ge2 hk F hn hn2]; simp only [h1]
              cases isC with
              | true =>
                  by_cases hq : q₂ = 5
                  · subst hq
                    simp only [↓reduceIte, FOMFormula.realize_and, FOMFormula.realize_not,
                      FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2, true_and, cLB, cLH,
                      realize_csaLtWFOM hn2 hk, realize_csaInternalFOM hn2 hk,
                      realize_tupleIsZeroFOM hn]
                    by_cases hj : lexRank (u₁ ∘ csaToBit F) < k * bitWidth n + 1
                    · by_cases hr : 1 ≤ lexRank (u₁ ∘ csaToHeap F) ∧
                          lexRank (u₁ ∘ csaToHeap F) < 2 ^ (k * bitWidth n)
                      · by_cases hj0 : lexRank (u₁ ∘ csaToBit F) = 0
                        · simp only [hj, hr, and_self, ↓reduceDIte]
                          simp [hj0, Prod.mk.injEq, ht12]
                        · have hjlt : lexRank (u₁ ∘ csaToBit F) - 1 < n ^ csaH k := by
                            have := csaW_lt hn2 hk; change k * bitWidth n + 1 < n ^ csaH k at this
                            omega
                          simp only [hj, hr, and_self, hj0, ↓reduceDIte, Prod.mk.injEq,
                            ht_eq, true_and, not_false_eq_true,
                            realize_csaPredBitTupleFOM F hn u₁ u₂ hj0 hjlt]
                      · simp only [hj, hr, ↓reduceDIte, true_and, false_and, iff_false]
                        split_ifs <;> simp [Prod.mk.injEq, ht12, hne_old]
                    · simp [hj, Prod.mk.injEq, ht12]
                  · simp only [hq, ↓reduceIte, FOMFormula.realize_bot, iff_false]
                    split_ifs <;> simp [Prod.mk.injEq, ht_eq, ht12, hne_old, Ne.symm hq]
              | false =>
                  by_cases hq : q₂ = 9
                  · subst hq
                    simp only [Bool.false_eq_true, ↓reduceIte, FOMFormula.realize_and,
                      FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2, true_and, cLB, cLH,
                      realize_csaLtWFOM hn2 hk, realize_csaInternalFOM hn2 hk,
                      realize_csaSameTupleFOM F hn]
                    by_cases hj : lexRank (u₁ ∘ csaToBit F) < k * bitWidth n + 1
                    · by_cases hr : 1 ≤ lexRank (u₁ ∘ csaToHeap F) ∧
                          lexRank (u₁ ∘ csaToHeap F) < 2 ^ (k * bitWidth n)
                      · simp [hj, hr, Prod.mk.injEq, ht_eq]
                      · simp only [hj, hr, ↓reduceDIte, true_and, false_and, iff_false]
                        split_ifs <;> simp [Prod.mk.injEq, ht12, hne_old]
                    · simp [hj, Prod.mk.injEq, ht12]
                  · simp only [Bool.false_eq_true, hq, ↓reduceIte, FOMFormula.realize_bot,
                      iff_false]
                    split_ifs <;> simp [Prod.mk.injEq, ht_eq, ht12, hne_old, Ne.symm hq]
            · rw [csaCirc_child_n1 hk F hn hn2]
              simp only [h1, Prod.mk.injEq, ht12, reduceCtorEq, false_and, false_iff]
              cases isC <;> (split_ifs <;> simp [FOMFormula.realize_and, FOMFormula.realize_relabel,
                realize_isGeTwoFOM hn, hn2])
      | zero | root =>
          simp only [FOMFormula.realize_bot, iff_false]
          by_cases hn2 : 2 ≤ n
          · rw [csaCirc_child_ge2 hk F hn hn2]; simp only [h1]
            split_ifs <;> simp [Prod.mk.injEq, ht_eq, ht12, hne_old]
          · rw [csaCirc_child_n1 hk F hn hn2]; simp [h1, Prod.mk.injEq, ht12]

private theorem csa_child_spec_fa (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    (n : ℕ) (hn : 0 < n) (stage2 : Bool) (q₁ : Fin 10) (t₁ t₂ : Fin (F.tags + 24)) (p : Fin 2)
    (u₁ u₂ : Fin (csaD F) → Fin n) (h1 : csaTagEquiv F t₁ = .inr (.fa stage2 q₁)) :
    (csaCirc hk F n hn).child (t₁, u₁) p = (t₂, u₂) ↔
      FOMFormula.Realize (csaChildFormula F t₁ t₂ p) (Sum.elim u₁ u₂) := by
  have cL : (Sum.elim u₁ u₂ ∘ (Sum.inl : Fin (csaD F) → Fin (csaD F) ⊕ Fin (csaD F))) = u₁ := by
    funext i; rfl
  have cLB : (Sum.elim u₁ u₂ ∘ ((Sum.inl : Fin (csaD F) → Fin (csaD F) ⊕ Fin (csaD F)) ∘
      csaToBit F)) = u₁ ∘ csaToBit F := by funext i; rfl
  unfold csaChildFormula; simp only [h1]
  cases h2 : csaTagEquiv F t₂ with
  | inl s₂ =>
      have hne_self : t₁ ≠ t₂ := fun h => by
        have := congrArg (csaTagEquiv F) h; simp [h1, h2] at this
      have hne_c : ∀ c, csaTag F c ≠ t₂ := fun c h => by
        have := congrArg (csaTagEquiv F) h; simp [csaTagEquiv_csaTag, h2] at this
      simp only [FOMFormula.realize_bot, iff_false]
      by_cases hn2 : 2 ≤ n
      · rw [csaCirc_child_ge2 hk F hn hn2]; simp only [h1]
        by_cases hr : 1 ≤ lexRank (u₁ ∘ csaToHeap F) ∧
            lexRank (u₁ ∘ csaToHeap F) < 2 ^ (k * bitWidth n) ∧
            lexRank (u₁ ∘ csaToBit F) < k * bitWidth n + 1
        · simp only [hr, and_self, ↓reduceDIte]
          cases stage2 <;> cases faChild q₁ p <;> split_ifs <;> simp [hne_c]
        · simp only [hr, ↓reduceDIte, Prod.mk.injEq, hne_self, false_and, not_false_eq_true]
      · rw [csaCirc_child_n1 hk F hn hn2]; simp [h1, hne_self]
  | inr c₂ =>
      have ht_eq : ∀ c, csaTag F c = t₂ ↔ c = c₂ := fun c =>
        ⟨fun h => by
          have := congrArg (csaTagEquiv F) h; simp only [csaTagEquiv_csaTag, h2] at this
          injection this,
         fun h => (csaTagEquiv F).injective (by simp [csaTagEquiv_csaTag, h, h2])⟩
      have ht12 : t₁ = t₂ ↔ CSATag.fa stage2 q₁ = c₂ :=
        ⟨fun h => by
          have := congrArg (csaTagEquiv F) h; simp only [h1, h2] at this; injection this,
         fun h => (csaTagEquiv F).injective (by simp [h1, h2, h])⟩
      have hact := realize_csaFaActFOM hk F hn u₁
      simp only [FOMFormula.realize_or]
      by_cases hA : (csaFaActFOM F).Realize u₁
      · have hA' := hact.mp hA
        have hn2 : 2 ≤ n := hA'.1
        have hr : 1 ≤ lexRank (u₁ ∘ csaToHeap F) ∧
            lexRank (u₁ ∘ csaToHeap F) < 2 ^ (k * bitWidth n) ∧
            lexRank (u₁ ∘ csaToBit F) < k * bitWidth n + 1 := hA'.2
        have hself_f : ¬ FOMFormula.Realize (if c₂ = .fa stage2 q₁ then
            FOMFormula.and (FOMFormula.not ((csaFaActFOM F).relabel Sum.inl)) (csaEqSelfFOM F)
            else .bot) (Sum.elim u₁ u₂) := by
          split_ifs
          · rw [FOMFormula.realize_and, FOMFormula.realize_not, FOMFormula.realize_relabel, cL]
            exact fun ⟨h, _⟩ => h hA
          · simp
        rw [csaCirc_child_ge2 hk F hn hn2]
        simp only [h1, hr, and_self, ↓reduceDIte, hself_f, or_false]
        have hcube := two_pow_csaL_succ_lt hn2 hk
        have h2r : 2 * lexRank (u₁ ∘ csaToHeap F) + (if false then 1 else 0) < n ^ csaH k := by
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          change 2 * lexRank (u₁ ∘ csaToHeap F) < n ^ (2 * k + 2)
          rw [pow_succ] at hcube; omega
        have h2r1 : 2 * lexRank (u₁ ∘ csaToHeap F) + (if true then 1 else 0) < n ^ csaH k := by
          simp only [↓reduceIte]
          change 2 * lexRank (u₁ ∘ csaToHeap F) + 1 < n ^ (2 * k + 2)
          rw [pow_succ] at hcube; omega
        cases stage2 with
        | true =>
            simp only [↓reduceIte]
            cases faChild q₁ p with
            | inA =>
                cases c₂ with
                | fa s₂ q₂ => cases s₂ with
                  | false =>
                      by_cases hq : q₂ = 9
                      · subst hq
                        simp [Prod.mk.injEq, ht_eq, FOMFormula.realize_and,
                          FOMFormula.realize_relabel, cL, hA, realize_csaSameTupleFOM F hn]
                      · simp [hq, Prod.mk.injEq, ht_eq, Ne.symm hq]
                  | true => simp [Prod.mk.injEq, ht_eq]
                | _ => simp [Prod.mk.injEq, ht_eq]
            | inB =>
                cases c₂ with
                | out b => cases b with
                  | true =>
                      simp only [Prod.mk.injEq, ht_eq, true_and, FOMFormula.realize_and,
                        FOMFormula.realize_relabel, cL, hA,
                        realize_csaDblHeapTupleFOM F hn2 true u₁ u₂ h2r1, ↓reduceIte]
                  | false => simp [Prod.mk.injEq, ht_eq]
                | _ => simp [Prod.mk.injEq, ht_eq]
            | inC =>
                by_cases hj0 : lexRank (u₁ ∘ csaToBit F) = 0
                · simp only [hj0, ↓reduceIte]
                  cases c₂ with
                  | zero =>
                      simp [Prod.mk.injEq, ht_eq, FOMFormula.realize_and,
                        FOMFormula.realize_relabel, cL, cLB, hA, realize_tupleIsZeroFOM hn, hj0,
                        realize_csaSameTupleFOM F hn]
                  | fa s₂ q₂ => cases s₂ with
                    | false =>
                        by_cases hq : q₂ = 5
                        · simp [hq, Prod.mk.injEq, ht_eq, FOMFormula.realize_and,
                            FOMFormula.realize_not, FOMFormula.realize_relabel, cLB,
                            realize_tupleIsZeroFOM hn, hj0]
                        · simp [hq, Prod.mk.injEq, ht_eq]
                    | true => simp [Prod.mk.injEq, ht_eq]
                  | _ => simp [Prod.mk.injEq, ht_eq]
                · have hjlt : lexRank (u₁ ∘ csaToBit F) - 1 < n ^ csaH k := by
                    have := csaW_lt hn2 hk; change k * bitWidth n + 1 < n ^ csaH k at this; omega
                  simp only [hj0, ↓reduceIte]
                  cases c₂ with
                  | zero =>
                      simp [Prod.mk.injEq, ht_eq, FOMFormula.realize_and,
                        FOMFormula.realize_relabel, cLB, realize_tupleIsZeroFOM hn, hj0]
                  | fa s₂ q₂ => cases s₂ with
                    | false =>
                        by_cases hq : q₂ = 5
                        · subst hq
                          simp [Prod.mk.injEq, ht_eq, FOMFormula.realize_and,
                            FOMFormula.realize_not, FOMFormula.realize_relabel, cL, cLB, hA,
                            realize_tupleIsZeroFOM hn, hj0,
                            realize_csaPredBitTupleFOM F hn u₁ u₂ hj0 hjlt]
                        · simp [hq, Prod.mk.injEq, ht_eq, Ne.symm hq]
                    | true => simp [Prod.mk.injEq, ht_eq]
                  | _ => simp [Prod.mk.injEq, ht_eq]
            | internal q' =>
                cases c₂ with
                | fa s₂ q₂ => cases s₂ with
                  | true =>
                      by_cases hq : q₂ = q'
                      · subst hq
                        simp [Prod.mk.injEq, ht_eq, FOMFormula.realize_and,
                          FOMFormula.realize_relabel, cL, hA, realize_csaSameTupleFOM F hn]
                      · simp [hq, Prod.mk.injEq, ht_eq, Ne.symm hq]
                  | false => simp [Prod.mk.injEq, ht_eq]
                | _ => simp [Prod.mk.injEq, ht_eq]
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases faChild q₁ p with
            | inA =>
                cases c₂ with
                | out b => cases b with
                  | false =>
                      simp only [Prod.mk.injEq, ht_eq, true_and, FOMFormula.realize_and,
                        FOMFormula.realize_relabel, cL, hA,
                        realize_csaDblHeapTupleFOM F hn2 false u₁ u₂ h2r,
                        Bool.false_eq_true, ↓reduceIte, add_zero]
                  | true => simp [Prod.mk.injEq, ht_eq]
                | _ => simp [Prod.mk.injEq, ht_eq]
            | inB =>
                cases c₂ with
                | out b => cases b with
                  | true =>
                      simp only [Prod.mk.injEq, ht_eq, true_and, FOMFormula.realize_and,
                        FOMFormula.realize_relabel, cL, hA,
                        realize_csaDblHeapTupleFOM F hn2 false u₁ u₂ h2r,
                        Bool.false_eq_true, ↓reduceIte, add_zero]
                  | false => simp [Prod.mk.injEq, ht_eq]
                | _ => simp [Prod.mk.injEq, ht_eq]
            | inC =>
                cases c₂ with
                | out b => cases b with
                  | false =>
                      simp only [Prod.mk.injEq, ht_eq, true_and, FOMFormula.realize_and,
                        FOMFormula.realize_relabel, cL, hA,
                        realize_csaDblHeapTupleFOM F hn2 true u₁ u₂ h2r1, ↓reduceIte]
                  | true => simp [Prod.mk.injEq, ht_eq]
                | _ => simp [Prod.mk.injEq, ht_eq]
            | internal q' =>
                cases c₂ with
                | fa s₂ q₂ => cases s₂ with
                  | false =>
                      by_cases hq : q₂ = q'
                      · subst hq
                        simp [Prod.mk.injEq, ht_eq, FOMFormula.realize_and,
                          FOMFormula.realize_relabel, cL, hA, realize_csaSameTupleFOM F hn]
                      · simp [hq, Prod.mk.injEq, ht_eq, Ne.symm hq]
                  | true => simp [Prod.mk.injEq, ht_eq]
                | _ => simp [Prod.mk.injEq, ht_eq]
      · have hch_self : (csaCirc hk F n hn).child (t₁, u₁) p = (t₁, u₁) := by
          by_cases hn2 : 2 ≤ n
          · have hnr : ¬ (1 ≤ lexRank (u₁ ∘ csaToHeap F) ∧
                lexRank (u₁ ∘ csaToHeap F) < 2 ^ (k * bitWidth n) ∧
                lexRank (u₁ ∘ csaToBit F) < k * bitWidth n + 1) := fun h => hA (hact.mpr ⟨hn2, h⟩)
            rw [csaCirc_child_ge2 hk F hn hn2]; simp only [h1, hnr, ↓reduceDIte]
          · rw [csaCirc_child_n1 hk F hn hn2]; simp only [h1]
        rw [hch_self, or_iff_right]
        · simp only [Prod.mk.injEq, ht12]
          by_cases hc : c₂ = .fa stage2 q₁
          · simp [hc, FOMFormula.realize_and, FOMFormula.realize_not, FOMFormula.realize_relabel,
              cL, hA, realize_csaEqSelfFOM]
          · simp [hc, Ne.symm hc]
        · have hAn : ¬ FOMFormula.Realize ((csaFaActFOM F).relabel Sum.inl) (Sum.elim u₁ u₂) := by
            rw [FOMFormula.realize_relabel, cL]; exact hA
          cases stage2 with
          | true =>
              simp only [↓reduceIte]
              cases faChild q₁ p <;>
                (cases c₂ with
                  | out b => cases b <;> first | exact fun h => hAn h.1 | simp
                  | fa s q =>
                      cases s <;>
                        first | (simp; done) |
                          (dsimp only; split_ifs <;> first | exact fun h => hAn h.1 | simp)
                  | zero => first | exact fun h => hAn h.1 | simp
                  | root => simp)
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases faChild q₁ p <;>
                (cases c₂ with
                  | out b => cases b <;> first | exact fun h => hAn h.1 | simp
                  | fa s q =>
                      cases s <;>
                        first | (simp; done) |
                          (dsimp only; split_ifs <;> first | exact fun h => hAn h.1 | simp)
                  | zero => simp
                  | root => simp)

private theorem csa_child_spec (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    (n : ℕ) (hn : 0 < n) (t₁ t₂ : Fin (F.tags + 24)) (p : Fin 2)
    (u₁ u₂ : Fin (csaD F) → Fin n) :
    (csaCirc hk F n hn).child (t₁, u₁) p = (t₂, u₂) ↔
      FOMFormula.Realize (csaChildFormula F t₁ t₂ p) (Sum.elim u₁ u₂) := by
  cases h1 : csaTagEquiv F t₁ with
  | inl s₁ =>
      unfold csaChildFormula; simp only [h1]
      cases h2 : csaTagEquiv F t₂ with
      | inl s₂ =>
          have hc : (Sum.elim u₁ u₂ ∘ Sum.map (csaToOld F) (csaToOld F)) =
              Sum.elim (u₁ ∘ csaToOld F) (u₂ ∘ csaToOld F) := by funext z; cases z <;> rfl
          have hch_old : (csaCirc hk F n hn).child (t₁, u₁) p =
              ((csaTagEquiv F).symm (.inl ((F.circuit n hn).child (s₁, u₁ ∘ csaToOld F) p).1),
                padTuple (d := csaD F) hn ((F.circuit n hn).child (s₁, u₁ ∘ csaToOld F) p).2) := by
            by_cases hn2 : 2 ≤ n
            · rw [csaCirc_child_ge2 hk F hn hn2]; simp [h1]
            · rw [csaCirc_child_n1 hk F hn hn2]; simp [h1]
          rw [hch_old]
          simp only [Prod.mk.injEq, FOMFormula.realize_and, FOMFormula.realize_relabel]
          rw [hc, realize_isZeroTailFOM,
            ← F.child_spec n hn s₁ s₂ p (u₁ ∘ csaToOld F) (u₂ ∘ csaToOld F)]
          constructor
          · rintro ⟨ht, hu⟩
            have hs : ((F.circuit n hn).child (s₁, u₁ ∘ csaToOld F) p).1 = s₂ := by
              have := congrArg (csaTagEquiv F) ht
              simp only [Equiv.apply_symm_apply, h2] at this; injection this
            refine ⟨Prod.ext hs (funext fun i => ?_), fun i hi => by
              rw [← hu]; simp [padTuple_apply, Nat.not_lt.mpr hi]⟩
            have hci := congrFun hu (csaToOld F i)
            simp only [padTuple_apply, csaToOld_val, i.isLt, ↓reduceDIte] at hci; exact hci
          · rintro ⟨hch, hzero⟩
            refine ⟨(csaTagEquiv F).injective (by simp [(Prod.mk.inj hch).1, h2]),
              funext fun i => ?_⟩
            by_cases hi : i.val < F.dim
            · rw [(Prod.mk.inj hch).2, padTuple_apply_lt hn _ hi]; rfl
            · rw [padTuple_apply_ge hn _ (Nat.le_of_not_lt hi)]
              exact Fin.ext (hzero i (Nat.le_of_not_lt hi)).symm
      | inr _ =>
          have hch_old : (csaCirc hk F n hn).child (t₁, u₁) p =
              ((csaTagEquiv F).symm (.inl ((F.circuit n hn).child (s₁, u₁ ∘ csaToOld F) p).1),
                padTuple (d := csaD F) hn ((F.circuit n hn).child (s₁, u₁ ∘ csaToOld F) p).2) := by
            by_cases hn2 : 2 ≤ n
            · rw [csaCirc_child_ge2 hk F hn hn2]; simp [h1]
            · rw [csaCirc_child_n1 hk F hn hn2]; simp [h1]
          rw [hch_old]
          simp only [Prod.mk.injEq, FOMFormula.realize_bot, iff_false, not_and]
          intro ht _; have := congrArg (csaTagEquiv F) ht; simp [h2] at this
  | inr c₁ => cases c₁ with
    | out isC => exact csa_child_spec_out hk F n hn isC t₁ t₂ p u₁ u₂ h1
    | fa stage2 q₁ => exact csa_child_spec_fa hk F n hn stage2 q₁ t₁ t₂ p u₁ u₂ h1
    | zero =>
        unfold csaChildFormula; simp only [h1]
        have hch_z : (csaCirc hk F n hn).child (t₁, u₁) p = (t₁, u₁) := by
          by_cases hn2 : 2 ≤ n
          · rw [csaCirc_child_ge2 hk F hn hn2]; simp [h1]
          · rw [csaCirc_child_n1 hk F hn hn2]; simp [h1]
        rw [hch_z]
        cases h2 : csaTagEquiv F t₂ with
        | inl _ =>
            have hne : t₁ ≠ t₂ := fun h => by
              have := congrArg (csaTagEquiv F) h; simp [h1, h2] at this
            simp [hne]
        | inr c₂ => cases c₂ with
          | zero =>
              have ht12 : t₁ = t₂ := (csaTagEquiv F).injective (h1.trans h2.symm)
              simp [Prod.mk.injEq, ht12, realize_csaEqSelfFOM]
          | _ =>
              have hne : t₁ ≠ t₂ := fun h => by
                have := congrArg (csaTagEquiv F) h; simp [h1, h2] at this
              simp [hne]
    | root =>
        have cL : (Sum.elim u₁ u₂ ∘ (Sum.inl : Fin (csaD F) → Fin (csaD F) ⊕ Fin (csaD F))) = u₁ :=
          by funext i; rfl
        have cLB : (Sum.elim u₁ u₂ ∘ ((Sum.inl : Fin (csaD F) → Fin (csaD F) ⊕ Fin (csaD F)) ∘
            csaToBit F)) = u₁ ∘ csaToBit F := by funext i; rfl
        have cRH : (Sum.elim u₁ u₂ ∘ ((Sum.inr : Fin (csaD F) → Fin (csaD F) ⊕ Fin (csaD F)) ∘
            csaToHeap F)) = u₂ ∘ csaToHeap F := by funext i; rfl
        unfold csaChildFormula; simp only [h1]
        cases h2 : csaTagEquiv F t₂ with
        | inl _ =>
            have hne_self : t₁ ≠ t₂ := fun h => by
              have := congrArg (csaTagEquiv F) h; simp [h1, h2] at this
            have hne_out : ∀ b, csaTag F (.out b) ≠ t₂ := fun b h => by
              have := congrArg (csaTagEquiv F) h; simp [csaTagEquiv_csaTag, h2] at this
            simp only [FOMFormula.realize_bot, iff_false]
            by_cases hn2 : 2 ≤ n
            · rw [csaCirc_child_ge2 hk F hn hn2]; simp only [h1]
              split_ifs <;> simp [Prod.mk.injEq, hne_self, hne_out]
            · rw [csaCirc_child_n1 hk F hn hn2]; simp [h1, Prod.mk.injEq, hne_self]
        | inr c₂ => cases c₂ with
          | out isC =>
              have hne_self : t₁ ≠ t₂ := fun h => by
                have := congrArg (csaTagEquiv F) h; simp [h1, h2] at this
              have ht_out : ∀ b, csaTag F (.out b) = t₂ ↔ b = isC := fun b =>
                ⟨fun h => by
                  have := congrArg (csaTagEquiv F) h
                  simp only [csaTagEquiv_csaTag, h2] at this
                  injection this with h'; injection h',
                 fun h => (csaTagEquiv F).injective (by simp [csaTagEquiv_csaTag, h, h2])⟩
              by_cases hn2 : 2 ≤ n
              · have h1lt : 1 < n ^ csaH k := by
                  have hcube := two_pow_csaL_succ_lt hn2 hk
                  have : 1 < 2 ^ (k * bitWidth n + 1) := by
                    have := Nat.one_le_pow (k * bitWidth n) 2 (by decide); rw [pow_succ]; omega
                  change 1 < n ^ (2 * k + 2); omega
                rw [csaCirc_child_ge2 hk F hn hn2]
                simp only [h1, FOMFormula.realize_and, FOMFormula.realize_relabel,
                  realize_isGeTwoFOM hn, hn2, true_and, cLB, cRH, realize_csaLtWFOM hn2 hk,
                  realize_isOneTupleFOM hn2 (H := csaH k) (by rw [csaH_eq]; omega),
                  realize_isZeroTailFOM, csaEqFreeFOM, csaEqBitFOM, FOMFormula.realize_iAnd,
                  FOMFormula.realize_eq, Sum.elim_inl, Sum.elim_inr]
                have hsel_iff : FOMFormula.Realize
                    (if isC then FOMFormula.isOne (L := emptyLanguage) (.inl (csaSelIdx F))
                     else FOMFormula.isZero (L := emptyLanguage) (.inl (csaSelIdx F)))
                    (Sum.elim u₁ u₂) ↔
                    (u₁ (csaSelIdx F)).val < 2 ∧ decide ((u₁ (csaSelIdx F)).val = 1) = isC := by
                  cases isC with
                  | true =>
                      simp only [↓reduceIte, FOMFormula.realize_isOne, Sum.elim_inl,
                        decide_eq_true_eq]
                      omega
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte, FOMFormula.realize_isZero,
                        Sum.elim_inl, decide_eq_false_iff_not]
                      omega
                rw [hsel_iff]
                by_cases hact : lexRank (u₁ ∘ csaToBit F) < k * bitWidth n + 1 ∧
                    (u₁ (csaSelIdx F)).val < 2
                · simp only [hact, and_self, ↓reduceIte, Prod.mk.injEq, ht_out, true_and,
                    csaMkTuple_eq_iff F hn]
                  constructor
                  · rintro ⟨hsel, hf, hb, hh, ht⟩
                    refine ⟨hsel, hf, hb, ?_, ht⟩
                    have heq : u₂ ∘ csaToHeap F = lexEquiv.symm ⟨1, h1lt⟩ :=
                      funext fun i => (hh i).symm
                    rw [heq]; change (lexEquiv (lexEquiv.symm _)).val = _
                    rw [lexEquiv.apply_symm_apply]
                  · rintro ⟨hsel, hf, hb, hr1, ht⟩
                    refine ⟨hsel, hf, hb, fun i => ?_, ht⟩
                    have heq : lexEquiv.symm ⟨1, h1lt⟩ = u₂ ∘ csaToHeap F :=
                      lexEquiv.injective (Fin.ext (by
                        change (lexEquiv (lexEquiv.symm _)).val = lexRank (u₂ ∘ csaToHeap F)
                        rw [lexEquiv.apply_symm_apply]; exact hr1.symm))
                    exact congrFun heq i
                · simp only [hact, ↓reduceIte, Prod.mk.injEq, hne_self, false_and, false_iff]
                  rintro ⟨hj, ⟨hsel, _⟩, _⟩; exact hact ⟨hj, hsel⟩
              · rw [csaCirc_child_n1 hk F hn hn2]
                simp [h1, Prod.mk.injEq, hne_self, FOMFormula.realize_and,
                  FOMFormula.realize_relabel, realize_isGeTwoFOM hn, hn2]
          | root =>
              have ht12 : t₁ = t₂ := (csaTagEquiv F).injective (h1.trans h2.symm)
              have hne_out : ∀ b, csaTag F (.out b) ≠ t₂ := fun b h => by
                have := congrArg (csaTagEquiv F) h; simp [csaTagEquiv_csaTag, h2] at this
              by_cases hn2 : 2 ≤ n
              · rw [csaCirc_child_ge2 hk F hn hn2]
                simp only [h1, FOMFormula.realize_and, FOMFormula.realize_not,
                  FOMFormula.realize_relabel, cL, realize_csaRootActFOM hk F hn, hn2, true_and,
                  realize_csaEqSelfFOM]
                by_cases hact : lexRank (u₁ ∘ csaToBit F) < k * bitWidth n + 1 ∧
                    (u₁ (csaSelIdx F)).val < 2
                · simp only [hact, and_self, ↓reduceIte, Prod.mk.injEq, hne_out, false_and,
                    not_true_eq_false]
                · simp only [hact, ↓reduceIte, Prod.mk.injEq, ht12, true_and, not_false_eq_true]
              · rw [csaCirc_child_n1 hk F hn hn2]; simp only [h1]
                simp [Prod.mk.injEq, ht12, FOMFormula.realize_and, FOMFormula.realize_not,
                  FOMFormula.realize_relabel, cL, realize_csaRootActFOM hk F hn, hn2,
                  realize_csaEqSelfFOM]
          | _ =>
              have hne_self : t₁ ≠ t₂ := fun h => by
                have := congrArg (csaTagEquiv F) h; simp [h1, h2] at this
              have hne_out : ∀ b, csaTag F (.out b) ≠ t₂ := fun b h => by
                have := congrArg (csaTagEquiv F) h; simp [csaTagEquiv_csaTag, h2] at this
              simp only [FOMFormula.realize_bot, iff_false]
              by_cases hn2 : 2 ≤ n
              · rw [csaCirc_child_ge2 hk F hn hn2]; simp only [h1]
                split_ifs <;> simp [Prod.mk.injEq, hne_self, hne_out]
              · rw [csaCirc_child_n1 hk F hn hn2]; simp [h1, Prod.mk.injEq, hne_self]

/-! #### Semantics proof `csa_computes` -/

private theorem csa_computes (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P)
    (n : ℕ) (hn : 0 < n) (x : Fin n → Bool) (vjs : Fin (m + csaH k + 1) → Fin n) :
    (csaCirc hk F n hn).evalGate x (csaTag F .root, padTuple (d := csaD F) hn vjs) = true ↔
      (2 ≤ n ∧ lexRank (fun i : Fin (csaH k) => vjs (Fin.castSucc (Fin.natAdd m i))) <
          k * bitWidth n + 1 ∧
        (vjs (Fin.last (m + csaH k))).val < 2 ∧
        (let f : ℕ → Bool := fun idx =>
          if hv : validLeaf n k idx then
            @decide (P n hn x (Fin.append (fun i : Fin m => vjs (Fin.castSucc (Fin.castAdd _ i)))
              (decodeLeaf n k idx hv))) (Classical.propDecidable _)
          else false
         let pair := csaNodePair (k * bitWidth n) f (k * bitWidth n) 1
         let bit := if (vjs (Fin.last (m + csaH k))).val = 1 then pair.2 else pair.1
         bit (lexRank (fun i : Fin (csaH k) => vjs (Fin.castSucc (Fin.natAdd m i)))) = true)) := by
  have hFdim : F.dim ≤ csaD F := Nat.le_max_left _ _
  let v : Fin m → Fin n := fun i => vjs (Fin.castSucc (Fin.castAdd (csaH k) i))
  let j₀ : Fin (csaH k) → Fin n := fun i => vjs (Fin.castSucc (Fin.natAdd m i))
  let sel₀ : Fin n := vjs (Fin.last (m + csaH k))
  have hp_free : padTuple (d := csaD F) hn vjs ∘ csaToFree F = v := by
    funext i
    simp only [Function.comp_apply, padTuple_apply, csaToFree_val,
      show i.val < m + csaH k + 1 by omega, ↓reduceDIte]
    rfl
  have hp_bit : padTuple (d := csaD F) hn vjs ∘ csaToBit F = j₀ := by
    funext i
    simp only [Function.comp_apply, padTuple_apply, csaToBit_val,
      show m + i.val < m + csaH k + 1 by omega, ↓reduceDIte]
    rfl
  have hp_sel : padTuple (d := csaD F) hn vjs (csaSelIdx F) = sel₀ := by
    simp only [padTuple_apply, csaSelIdx_val,
      show m + csaH k < m + csaH k + 1 by omega, ↓reduceDIte]
    rfl
  by_cases hn2 : 2 ≤ n
  · have hold : ∀ (s : Fin F.tags) (u : Fin (csaD F) → Fin n),
        (csaCirc hk F n hn).evalGate x ((csaTagEquiv F).symm (.inl s), u) =
          (F.circuit n hn).evalGate x (s, u ∘ csaToOld F) := by
      let S : Fin (F.tags + 24) × (Fin (csaD F) → Fin n) → Prop :=
        fun g => ∃ s, csaTagEquiv F g.1 = .inl s
      let proj : ∀ g, S g → Fin F.tags × (Fin F.dim → Fin n) :=
        fun g hg => (hg.choose, g.2 ∘ csaToOld F)
      have hpt : ∀ g (hg : S g), csaTagEquiv F g.1 = .inl (proj g hg).1 :=
        fun _ hg => hg.choose_spec
      let emb : Fin F.tags × (Fin F.dim → Fin n) → Fin (F.tags + 24) × (Fin (csaD F) → Fin n) :=
        fun h => ((csaTagEquiv F).symm (.inl h.1), padTuple (d := csaD F) hn h.2)
      have hemb : ∀ h, S (emb h) := fun h => ⟨h.1, by simp [emb]⟩
      have hpe : ∀ h, proj (emb h) (hemb h) = h := fun h => Prod.ext (by
        have := hpt (emb h) (hemb h); simp only [emb, Equiv.apply_symm_apply] at this
        injection this with h'; exact h'.symm)
        (funext fun i => by simp [proj, emb, padTuple_apply, csaToOld_val, i.isLt])
      have hsim := BoolNC1Circuit.evalGate_eq_of_embed (F.circuit n hn) (csaCirc hk F n hn) x
        S proj emb hemb hpe
        (fun g hg => by rw [csaCirc_level_old_ge2 hk F hn hn2 g (hpt g hg)])
        (fun g hg => by rw [csaCirc_kind_ge2 hk F hn hn2]; simp [hpt g hg]; rfl)
        (fun g hg => by rw [csaCirc_inputPos hk F hn]; simp [hpt g hg]; rfl)
        (fun g hg _ => by rw [csaCirc_child_ge2 hk F hn hn2]; simp only [hpt g hg, emb]; rfl)
        (fun g hg _ => by rw [csaCirc_child_ge2 hk F hn hn2]; simp only [hpt g hg, emb]; rfl)
      intro s u
      have hS : S ((csaTagEquiv F).symm (.inl s), u) := ⟨s, by simp⟩
      have h1 := hsim _ hS
      have hpr : proj _ hS = (s, u ∘ csaToOld F) := Prod.ext (by
        have h2 := hpt _ hS; simp only [Equiv.apply_symm_apply] at h2
        injection h2 with h2'; exact h2'.symm) rfl
      rwa [hpr] at h1
    have hcube : 2 ^ (k * bitWidth n + 1) < n ^ csaH k := two_pow_csaL_succ_lt hn2 hk
    have hWlt : k * bitWidth n + 1 < n ^ csaH k := csaW_lt hn2 hk
    have hlr : ∀ (a : ℕ) (ha : a < n ^ csaH k),
        lexRank (lexEquiv.symm ⟨a, ha⟩ : Fin (csaH k) → Fin n) = a := fun a ha => by
      change (lexEquiv (lexEquiv.symm ⟨a, ha⟩)).val = a; rw [lexEquiv.apply_symm_apply]
    let f : ℕ → Bool := fun idx =>
      if hv : validLeaf n k idx then
        @decide (P n hn x (Fin.append v (decodeLeaf n k idx hv))) (Classical.propDecidable _)
      else false
    have hheap : ∀ (h : ℕ), h ≤ k * bitWidth n →
        ∀ (r : ℕ) (hlo : 2 ^ (k * bitWidth n - h) ≤ r) (hhi : r < 2 ^ (k * bitWidth n - h + 1))
        (j : ℕ) (hj : j < k * bitWidth n + 1),
        let hr_lt : r < n ^ csaH k := lt_trans hhi (lt_of_le_of_lt
          (Nat.pow_le_pow_right (by decide) (by omega)) hcube)
        let hj_lt : j < n ^ csaH k := lt_trans hj hWlt
        (csaCirc hk F n hn).evalGate x (csaTag F (.out false),
          csaMkTuple F hn v (lexEquiv.symm ⟨j, hj_lt⟩) (lexEquiv.symm ⟨r, hr_lt⟩)) =
            (csaNodePair (k * bitWidth n) f h r).1 j ∧
        (csaCirc hk F n hn).evalGate x (csaTag F (.out true),
          csaMkTuple F hn v (lexEquiv.symm ⟨j, hj_lt⟩) (lexEquiv.symm ⟨r, hr_lt⟩)) =
            (csaNodePair (k * bitWidth n) f h r).2 j := by
      intro h
      induction h with
      | zero =>
          intro _ r hlo hhi j hj
          simp only [Nat.sub_zero] at hlo hhi
          have hr_lt : r < n ^ csaH k := lt_trans hhi hcube
          have hj_lt : j < n ^ csaH k := lt_trans hj hWlt
          let jt : Fin (csaH k) → Fin n := lexEquiv.symm ⟨j, hj_lt⟩
          let rt : Fin (csaH k) → Fin n := lexEquiv.symm ⟨r, hr_lt⟩
          have hrt : lexRank rt = r := hlr r hr_lt
          have hjt : lexRank jt = j := hlr j hj_lt
          have hnot_int : ¬ (1 ≤ r ∧ r < 2 ^ (k * bitWidth n)) := by omega
          have hleaf : 2 ^ (k * bitWidth n) ≤ r ∧ r < 2 ^ (k * bitWidth n + 1) := ⟨hlo, hhi⟩
          constructor
          · by_cases hv : (!false) ∧ j = 0 ∧ validLeaf n k (r - 2 ^ (k * bitWidth n))
            · have hch : ∀ p, (csaCirc hk F n hn).child (csaTag F (.out false),
                  csaMkTuple F hn v jt rt) p =
                  ((csaTagEquiv F).symm (.inl F.outTag),
                    padTuple (d := csaD F) hn
                      (Fin.append v (decodeLeaf n k (r - 2 ^ (k * bitWidth n)) hv.2.2))) :=
                fun _ => by
                  rw [csaCirc_child_ge2 hk F hn hn2]
                  have hrt' : lexRank (csaMkTuple F hn v jt rt ∘ csaToHeap F) = r := by
                    rw [csaMkTuple_comp_toHeap, hrt]
                  have hjt' : lexRank (csaMkTuple F hn v jt rt ∘ csaToBit F) = j := by
                    rw [csaMkTuple_comp_toBit, hjt]
                  have hni' : ¬ (1 ≤ lexRank (csaMkTuple F hn v jt rt ∘ csaToHeap F) ∧
                      lexRank (csaMkTuple F hn v jt rt ∘ csaToHeap F) < 2 ^ (k * bitWidth n)) := by
                    rw [hrt']; exact hnot_int
                  have hlf' : 2 ^ (k * bitWidth n) ≤
                      lexRank (csaMkTuple F hn v jt rt ∘ csaToHeap F) ∧
                      lexRank (csaMkTuple F hn v jt rt ∘ csaToHeap F) <
                        2 ^ (k * bitWidth n + 1) := by
                    rw [hrt']; exact hleaf
                  have hv' : (!false) = true ∧ j = 0 ∧ validLeaf n k
                      (lexRank (csaMkTuple F hn v jt rt ∘ csaToHeap F) -
                        2 ^ (k * bitWidth n)) := by
                    rw [hrt']; exact hv
                  simp only [csaTagEquiv_csaTag, csaMkTuple_comp_toFree, hjt', hj,
                    ↓reduceDIte]
                  simp only [hni', hlf', hv', and_self, ↓reduceDIte]
                  congr 1; congr 1; congr 1
                  funext i; simp only [decodeLeaf_apply, hrt']
              have hp : padTuple (d := csaD F) hn
                  (Fin.append v (decodeLeaf n k (r - 2 ^ (k * bitWidth n)) hv.2.2)) ∘ csaToOld F =
                  padTuple (d := F.dim) hn
                    (Fin.append v (decodeLeaf n k (r - 2 ^ (k * bitWidth n)) hv.2.2)) :=
                padTuple_proj_eq hn hFdim _
              rw [(csaCirc hk F n hn).evalGate_and x (by
                rw [csaCirc_kind_ge2 hk F hn hn2]
                simp only [csaTagEquiv_csaTag, csaMkTuple_comp_toBit,
                  csaMkTuple_comp_toHeap, hlr, hj, ↓reduceIte]
                simp only [hnot_int, hleaf, hv, and_self, ↓reduceIte])]
              rw [hch 0, hch 1, Bool.and_self]
              rw [hold, hp]
              apply Bool.eq_iff_iff.mpr
              rw [F.computes]
              simp [csaNodePair_zero, f, hv.2.1, hv.2.2]
            · rw [(csaCirc hk F n hn).evalGate_const x (b := false) (by
                rw [csaCirc_kind_ge2 hk F hn hn2]
                simp only [csaTagEquiv_csaTag, csaMkTuple_comp_toBit,
                  csaMkTuple_comp_toHeap, hlr, hj, ↓reduceIte]
                simp only [hnot_int, hleaf, hv, and_self, ↓reduceIte])]
              simp only [csaNodePair_zero]
              by_cases hj0 : j = 0
              · have hnv : ¬ validLeaf n k (r - 2 ^ (k * bitWidth n)) := fun h => hv ⟨rfl, hj0, h⟩
                simp [hj0, f, hnv]
              · simp [hj0]
          · rw [(csaCirc hk F n hn).evalGate_const x (b := false) (by
              rw [csaCirc_kind_ge2 hk F hn hn2]
              simp only [csaTagEquiv_csaTag, csaMkTuple_comp_toBit,
                csaMkTuple_comp_toHeap, hlr, hj, hnot_int, hleaf, and_self, Bool.not_true,
                Bool.false_eq_true, false_and, ↓reduceIte])]
            rfl
      | succ h ih =>
          intro hh r hlo hhi j hj
          have hLh : k * bitWidth n - (h + 1) + 1 = k * bitWidth n - h := by omega
          have hr_ltL : r < 2 ^ (k * bitWidth n) := lt_of_lt_of_le hhi
            (Nat.pow_le_pow_right (by decide) (by omega))
          have hr_pos : 1 ≤ r := le_trans (Nat.one_le_pow _ _ (by decide)) hlo
          have hr_int : 1 ≤ r ∧ r < 2 ^ (k * bitWidth n) := ⟨hr_pos, hr_ltL⟩
          have hr_lt : r < n ^ csaH k := by
            have : 2 ^ (k * bitWidth n) ≤ 2 ^ (k * bitWidth n + 1) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have h2lo : 2 ^ (k * bitWidth n - h) ≤ 2 * r := by rw [← hLh, pow_succ, mul_comm]; omega
          have h2hi : 2 * r + 1 < 2 ^ (k * bitWidth n - h + 1) := by
            have : 2 ^ (k * bitWidth n - h + 1) = 2 * 2 ^ (k * bitWidth n - (h + 1) + 1) := by
              rw [hLh, pow_succ, mul_comm]
            omega
          have h2r_lt : 2 * r < n ^ csaH k := by rw [pow_succ] at hcube; omega
          have h2r1_lt : 2 * r + 1 < n ^ csaH k := by rw [pow_succ] at hcube; omega
          have hfa1 : ∀ (i : ℕ) (hi : i < k * bitWidth n + 1),
              let it : Fin (csaH k) → Fin n := lexEquiv.symm ⟨i, lt_trans hi hWlt⟩
              let rt : Fin (csaH k) → Fin n := lexEquiv.symm ⟨r, hr_lt⟩
              (csaCirc hk F n hn).evalGate x (csaTag F (.fa false 5), csaMkTuple F hn v it rt) =
                faCarry ((csaNodePair (k * bitWidth n) f h (2 * r)).1 i)
                  ((csaNodePair (k * bitWidth n) f h (2 * r)).2 i)
                  ((csaNodePair (k * bitWidth n) f h (2 * r + 1)).1 i) ∧
              (csaCirc hk F n hn).evalGate x (csaTag F (.fa false 9), csaMkTuple F hn v it rt) =
                faSum ((csaNodePair (k * bitWidth n) f h (2 * r)).1 i)
                  ((csaNodePair (k * bitWidth n) f h (2 * r)).2 i)
                  ((csaNodePair (k * bitWidth n) f h (2 * r + 1)).1 i) := by
            intro i hi
            let it : Fin (csaH k) → Fin n := lexEquiv.symm ⟨i, lt_trans hi hWlt⟩
            let rt : Fin (csaH k) → Fin n := lexEquiv.symm ⟨r, hr_lt⟩
            have hrt : lexRank rt = r := hlr r hr_lt
            have hit : lexRank it = i := hlr i (lt_trans hi hWlt)
            have hst1 := eval_faStage (csaCirc hk F n hn) x
              (fun q => (csaTag F (.fa false q), csaMkTuple F hn v it rt))
              (csaTag F (.out false), csaMkTuple F hn v it (lexEquiv.symm ⟨2 * r, h2r_lt⟩))
              (csaTag F (.out true), csaMkTuple F hn v it (lexEquiv.symm ⟨2 * r, h2r_lt⟩))
              (csaTag F (.out false), csaMkTuple F hn v it (lexEquiv.symm ⟨2 * r + 1, h2r1_lt⟩))
              (fun q => by
                rw [csaCirc_kind_ge2 hk F hn hn2]
                simp only [csaTagEquiv_csaTag, csaMkTuple_comp_toBit,
                  csaMkTuple_comp_toHeap, hrt, hit, hr_int.1, hr_int.2, hi, and_self, ↓reduceIte])
              (fun q p => by
                rw [csaCirc_child_ge2 hk F hn hn2]
                cases hfc : faChild q p <;>
                  simp only [csaTagEquiv_csaTag, hfc, csaMkTuple_comp_toFree,
                    csaMkTuple_comp_toBit, csaMkTuple_comp_toHeap, hrt, hit, hr_int.1, hr_int.2,
                    hi, and_self, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte])
            have ihL := ih (by omega) (2 * r) h2lo (by omega) i hi
            have ihR := ih (by omega) (2 * r + 1) (by omega) h2hi i hi
            rw [ihL.1, ihL.2, ihR.1] at hst1
            exact hst1
          have hfa2 : ∀ (i : ℕ) (hi : i < k * bitWidth n + 1),
              let it : Fin (csaH k) → Fin n := lexEquiv.symm ⟨i, lt_trans hi hWlt⟩
              let rt : Fin (csaH k) → Fin n := lexEquiv.symm ⟨r, hr_lt⟩
              let ab := csaNodePair (k * bitWidth n) f h (2 * r)
              let cd := csaNodePair (k * bitWidth n) f h (2 * r + 1)
              let u_i := faSum (ab.1 i) (ab.2 i) (cd.1 i)
              let vPrev_i := if i = 0 then false else
                faCarry (ab.1 (i - 1)) (ab.2 (i - 1)) (cd.1 (i - 1))
              (csaCirc hk F n hn).evalGate x (csaTag F (.fa true 5), csaMkTuple F hn v it rt) =
                faCarry u_i (cd.2 i) vPrev_i ∧
              (csaCirc hk F n hn).evalGate x (csaTag F (.fa true 9), csaMkTuple F hn v it rt) =
                faSum u_i (cd.2 i) vPrev_i := by
            intro i hi
            let it : Fin (csaH k) → Fin n := lexEquiv.symm ⟨i, lt_trans hi hWlt⟩
            let rt : Fin (csaH k) → Fin n := lexEquiv.symm ⟨r, hr_lt⟩
            have hrt : lexRank rt = r := hlr r hr_lt
            have hit : lexRank it = i := hlr i (lt_trans hi hWlt)
            let gC : Fin (F.tags + 24) × (Fin (csaD F) → Fin n) :=
              if i = 0 then (csaTag F .zero, csaMkTuple F hn v it rt)
              else (csaTag F (.fa false 5),
                csaMkTuple F hn v (lexEquiv.symm ⟨i - 1, lt_trans (by omega) hWlt⟩) rt)
            have hst2 := eval_faStage (csaCirc hk F n hn) x
              (fun q => (csaTag F (.fa true q), csaMkTuple F hn v it rt))
              (csaTag F (.fa false 9), csaMkTuple F hn v it rt)
              (csaTag F (.out true), csaMkTuple F hn v it (lexEquiv.symm ⟨2 * r + 1, h2r1_lt⟩))
              gC
              (fun q => by
                rw [csaCirc_kind_ge2 hk F hn hn2]
                simp only [csaTagEquiv_csaTag, csaMkTuple_comp_toBit,
                  csaMkTuple_comp_toHeap, hrt, hit, hr_int.1, hr_int.2, hi, and_self, ↓reduceIte])
              (fun q p => by
                rw [csaCirc_child_ge2 hk F hn hn2]
                cases hfc : faChild q p <;>
                  simp only [csaTagEquiv_csaTag, hfc, gC, csaMkTuple_comp_toFree,
                    csaMkTuple_comp_toBit, csaMkTuple_comp_toHeap, hrt, hit, hr_int.1, hr_int.2,
                    hi, and_self, ↓reduceDIte, ↓reduceIte])
            have hA := (hfa1 i hi).2
            have hB := (ih (by omega) (2 * r + 1) (by omega) h2hi i hi).2
            have hC : (csaCirc hk F n hn).evalGate x gC =
                if i = 0 then false else
                  faCarry ((csaNodePair (k * bitWidth n) f h (2 * r)).1 (i - 1))
                    ((csaNodePair (k * bitWidth n) f h (2 * r)).2 (i - 1))
                    ((csaNodePair (k * bitWidth n) f h (2 * r + 1)).1 (i - 1)) := by
              by_cases hi0 : i = 0
              · simp only [gC, hi0, ↓reduceIte]
                exact (csaCirc hk F n hn).evalGate_const x (b := false) (by
                  rw [csaCirc_kind_ge2 hk F hn hn2]; simp [csaTagEquiv_csaTag])
              · simp only [gC, hi0, ↓reduceIte]
                exact (hfa1 (i - 1) (by omega)).1
            rw [hA, hB, hC] at hst2
            exact hst2
          let jt : Fin (csaH k) → Fin n := lexEquiv.symm ⟨j, lt_trans hj hWlt⟩
          let rt : Fin (csaH k) → Fin n := lexEquiv.symm ⟨r, hr_lt⟩
          have hrt : lexRank rt = r := hlr r hr_lt
          have hjt : lexRank jt = j := hlr j (lt_trans hj hWlt)
          constructor
          · have hch : ∀ p, (csaCirc hk F n hn).child
                (csaTag F (.out false), csaMkTuple F hn v jt rt) p =
                (csaTag F (.fa true 9), csaMkTuple F hn v jt rt) := fun _ => by
              rw [csaCirc_child_ge2 hk F hn hn2]
              simp only [csaTagEquiv_csaTag, csaMkTuple_comp_toFree,
                csaMkTuple_comp_toBit, csaMkTuple_comp_toHeap, hrt, hjt, hj, hr_int.1, hr_int.2,
                and_self, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
            rw [(csaCirc hk F n hn).evalGate_and x (by
              rw [csaCirc_kind_ge2 hk F hn hn2]
              simp only [csaTagEquiv_csaTag, csaMkTuple_comp_toBit,
                csaMkTuple_comp_toHeap, hlr, hj, hr_int.1, hr_int.2, and_self,
                Bool.false_eq_true, ↓reduceIte])]
            rw [hch 0, hch 1, Bool.and_self]
            exact (hfa2 j hj).2
          · by_cases hj0 : j = 0
            · rw [(csaCirc hk F n hn).evalGate_const x (b := false) (by
                rw [csaCirc_kind_ge2 hk F hn hn2]
                simp only [csaTagEquiv_csaTag, csaMkTuple_comp_toBit,
                  csaMkTuple_comp_toHeap, hlr, hj, hr_int.1, hr_int.2, and_self, ↓reduceIte]
                simp only [hj0, ↓reduceIte])]
              simp [csaNodePair_succ, hj0]
            · have hch : ∀ p, (csaCirc hk F n hn).child
                  (csaTag F (.out true), csaMkTuple F hn v jt rt) p =
                  (csaTag F (.fa true 5),
                    csaMkTuple F hn v (lexEquiv.symm ⟨j - 1, lt_trans (by omega) hWlt⟩) rt) :=
                fun _ => by
                  rw [csaCirc_child_ge2 hk F hn hn2]
                  simp only [csaTagEquiv_csaTag, csaMkTuple_comp_toFree,
                    csaMkTuple_comp_toBit, csaMkTuple_comp_toHeap, hrt, hjt, hj, hr_int.1, hr_int.2,
                    hj0, and_self, ↓reduceDIte, ↓reduceIte]
              rw [(csaCirc hk F n hn).evalGate_and x (by
                rw [csaCirc_kind_ge2 hk F hn hn2]
                simp only [csaTagEquiv_csaTag, csaMkTuple_comp_toBit,
                  csaMkTuple_comp_toHeap, hlr, hj, hr_int.1, hr_int.2, hj0, and_self,
                  ↓reduceIte])]
              rw [hch 0, hch 1, Bool.and_self]
              simp only [csaNodePair_succ, hj0, ↓reduceIte]
              exact (hfa2 (j - 1) (by omega)).1
    by_cases hact : lexRank j₀ < k * bitWidth n + 1 ∧ sel₀.val < 2
    · have hj_eq : j₀ = lexEquiv.symm ⟨lexRank j₀, lt_trans hact.1 hWlt⟩ :=
        lexEquiv.injective (Fin.ext (by
          change lexRank j₀ = (lexEquiv (lexEquiv.symm _)).val
          rw [lexEquiv.apply_symm_apply]))
      have h1lt : 1 < n ^ csaH k := by
        have : 1 < 2 ^ (k * bitWidth n + 1) := by
          have := Nat.one_le_pow (k * bitWidth n) 2 (by decide); rw [pow_succ]; omega
        omega
      have hch_root : ∀ p, (csaCirc hk F n hn).child
          (csaTag F .root, padTuple (d := csaD F) hn vjs) p =
          (csaTag F (.out (sel₀.val = 1)),
            csaMkTuple F hn v (lexEquiv.symm ⟨lexRank j₀, lt_trans hact.1 hWlt⟩)
              (lexEquiv.symm ⟨1, h1lt⟩)) := fun _ => by
        rw [csaCirc_child_ge2 hk F hn hn2]
        simp only [csaTagEquiv_csaTag, hp_free, hp_bit, hp_sel, hact.1, hact.2,
          and_self, ↓reduceIte, ← hj_eq]
      rw [(csaCirc hk F n hn).evalGate_and x (by
        rw [csaCirc_kind_ge2 hk F hn hn2]
        simp only [csaTagEquiv_csaTag, hp_bit, hp_sel, hact.1, hact.2, and_self,
          ↓reduceIte])]
      simp only [hch_root, Bool.and_self]
      have hroot := hheap (k * bitWidth n) le_rfl 1 (by simp) (by simp) (lexRank j₀) hact.1
      by_cases hsel1 : sel₀.val = 1
      · have hrhs : (2 ≤ n ∧ lexRank j₀ < k * bitWidth n + 1 ∧ sel₀.val < 2 ∧
            (if sel₀.val = 1 then (csaNodePair (k * bitWidth n) f (k * bitWidth n) 1).2
             else (csaNodePair (k * bitWidth n) f (k * bitWidth n) 1).1) (lexRank j₀) = true) ↔
            (csaNodePair (k * bitWidth n) f (k * bitWidth n) 1).2 (lexRank j₀) = true := by
          have h12 : (1 : ℕ) < 2 := by decide
          simp only [hn2, hact.1, hsel1, h12, ↓reduceIte, true_and]
        change _ ↔ 2 ≤ n ∧ lexRank j₀ < k * bitWidth n + 1 ∧ sel₀.val < 2 ∧
          (if sel₀.val = 1 then (csaNodePair (k * bitWidth n) f (k * bitWidth n) 1).2
           else (csaNodePair (k * bitWidth n) f (k * bitWidth n) 1).1) (lexRank j₀) = true
        rw [hrhs]
        simp only [hsel1, decide_true]
        rw [hroot.2]
      · have hrhs : (2 ≤ n ∧ lexRank j₀ < k * bitWidth n + 1 ∧ sel₀.val < 2 ∧
            (if sel₀.val = 1 then (csaNodePair (k * bitWidth n) f (k * bitWidth n) 1).2
             else (csaNodePair (k * bitWidth n) f (k * bitWidth n) 1).1) (lexRank j₀) = true) ↔
            (csaNodePair (k * bitWidth n) f (k * bitWidth n) 1).1 (lexRank j₀) = true := by
          simp only [hn2, hact.1, hact.2, hsel1, ↓reduceIte, true_and]
        change _ ↔ 2 ≤ n ∧ lexRank j₀ < k * bitWidth n + 1 ∧ sel₀.val < 2 ∧
          (if sel₀.val = 1 then (csaNodePair (k * bitWidth n) f (k * bitWidth n) 1).2
           else (csaNodePair (k * bitWidth n) f (k * bitWidth n) 1).1) (lexRank j₀) = true
        rw [hrhs]
        simp only [hsel1, decide_false]
        rw [hroot.1]
    · rw [(csaCirc hk F n hn).evalGate_const x (b := false) (by
        rw [csaCirc_kind_ge2 hk F hn hn2]
        simp only [csaTagEquiv_csaTag, hp_bit, hp_sel, hact, ↓reduceIte])]
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro _ hj hsel _; exact hact ⟨hj, hsel⟩
  · rw [(csaCirc hk F n hn).evalGate_const x (b := false)
      (by rw [csaCirc_kind_n1 hk F hn hn2]; simp [csaTagEquiv_csaTag])]
    simp [hn2]

/-- Uniform `NC¹` 4-to-2 carry-save adder binary heap reducing the `n ^ k` indicator bits of a
`UniformBoolNC1MultiFamily (m + k) P` to two `(k * bitWidth n + 1)`-bit summands (`sel = 0` and
`sel = 1`) in depth `+ 13 * k * (Nat.log 2 n + 1) + 2`. -/
noncomputable def majCSA (hk : 1 ≤ k) (F : UniformBoolNC1MultiFamily (m + k) P) :
    UniformBoolNC1MultiFamily (m + (2 * k + 2) + 1) (fun n hn x vjs =>
      2 ≤ n ∧ lexRank (fun i : Fin (2 * k + 2) => vjs (Fin.castSucc (Fin.natAdd m i))) <
          k * bitWidth n + 1 ∧
        (vjs (Fin.last (m + (2 * k + 2)))).val < 2 ∧
        (let f : ℕ → Bool := fun idx =>
          if hv : validLeaf n k idx then
            @decide (P n hn x (Fin.append (fun i : Fin m => vjs (Fin.castSucc (Fin.castAdd _ i)))
              (decodeLeaf n k idx hv))) (Classical.propDecidable _)
          else false
         let pair := csaNodePair (k * bitWidth n) f (k * bitWidth n) 1
         let bit := if (vjs (Fin.last (m + (2 * k + 2)))).val = 1 then pair.2 else pair.1
         bit (lexRank (fun i : Fin (2 * k + 2) => vjs (Fin.castSucc (Fin.natAdd m i)))) = true)) :=
  { tags := F.tags + 24
    dim := csaD F
    dim_ge := le_trans (by rw [csaH_eq]; omega) (Nat.le_max_right F.dim (m + 2 * csaH k))
    outTag := csaTag F .root
    depthSlope := F.depthSlope + 13 * k
    depthConst := F.depthConst + 13 * k + 2
    circuit := csaCirc hk F
    depth_le := fun n hn => by
      have hF := F.depth_le n hn
      have hB := bitWidth_le_log_add_one n
      have hD := csaCirc_depth_le hk F hn
      have hmul : k * bitWidth n ≤ k * (Nat.log 2 n + 1) := Nat.mul_le_mul_left k hB
      have h13 : 13 * (k * bitWidth n) ≤ 13 * k * Nat.log 2 n + 13 * k := by
        calc 13 * (k * bitWidth n) ≤ 13 * (k * (Nat.log 2 n + 1)) := Nat.mul_le_mul_left 13 hmul
          _ = 13 * k * Nat.log 2 n + 13 * k := by ring
      rw [Nat.add_mul]; omega
    kindFormula := csaKindFormula F
    kind_isFO := csa_kind_isFO F
    kind_spec := csa_kind_spec hk F
    inputFormula := csaInputFormula F
    input_isFO := csa_input_isFO F
    input_spec := csa_input_spec hk F
    childFormula := csaChildFormula F
    child_isFO := csa_child_isFO F
    child_spec := csa_child_spec hk F
    computes := csa_computes hk F }

end MajCSA

end UniformBoolNC1MultiFamily

end Papers.arxiv_1704_08705
