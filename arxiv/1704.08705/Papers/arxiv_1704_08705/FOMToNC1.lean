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

public import Papers.arxiv_1704_08705.NC1Quant
public import Papers.arxiv_1704_08705.NC1Compare
public import Papers.arxiv_1704_08705.NC1CSA

/-!
# Compiling FOM Formulas to DLOGTIME-Uniform `NC¹`

Assembles the `O(k * log n)`-depth `maj` combinator (`majCSA` → `rippleAdd` → `rippleGeThreshold`,
plus singleton handling via `iteSingleton`) and compiles every `FOMFormula (wordLanguage Bool)`
into a DLOGTIME-uniform `NC¹` Boolean circuit family (`UniformBoolNC1MultiFamily.ofFOMFormula`),
establishing `FOM ⊆ DLOGTIME-uniform NC¹` directly under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.WordMSO (wordLanguage WordRel)
open Cslib.Logic.FO.Ordered (lexEquiv lexRank)

namespace UniformBoolNC1MultiFamily

/-! ### `O(k * log n)`-depth majority combinator `maj` -/

private theorem bitStreamVal_congr {f g : ℕ → Bool} {W : ℕ} (h : ∀ j < W, f j = g j) :
    bitStreamVal f W = bitStreamVal g W := by
  induction W with
  | zero => simp [bitStreamVal_zero]
  | succ k ih =>
      rw [bitStreamVal_succ, bitStreamVal_succ, ih (fun j hj => h j (by omega)),
        h k (Nat.lt_succ_self k)]

private theorem rippleCarry_congr {a₁ a₂ b₁ b₂ : ℕ → Bool} {W : ℕ}
    (ha : ∀ i < W, a₁ i = a₂ i) (hb : ∀ i < W, b₁ i = b₂ i) :
    ∀ j ≤ W, rippleCarry a₁ b₁ j = rippleCarry a₂ b₂ j
  | 0, _ => rfl
  | j + 1, hj => by
      simp only [rippleCarry, ha j (by omega), hb j (by omega),
        rippleCarry_congr ha hb j (by omega)]

private theorem rippleSumBit_congr {a₁ a₂ b₁ b₂ : ℕ → Bool} {W : ℕ}
    (ha : ∀ i < W, a₁ i = a₂ i) (hb : ∀ i < W, b₁ i = b₂ i) {j : ℕ} (hj : j < W) :
    rippleSumBit a₁ b₁ j = rippleSumBit a₂ b₂ j := by
  simp only [rippleSumBit_eq, ha j hj, hb j hj, rippleCarry_congr ha hb j (Nat.le_of_lt hj)]

private theorem csaW_bound (k n : ℕ) : k * bitWidth n + 1 ≤ k * Nat.log 2 n + (k + 1) := by
  have hB := bitWidth_le_log_add_one n
  have hmul : k * bitWidth n ≤ k * (Nat.log 2 n + 1) := Nat.mul_le_mul_left k hB
  rw [Nat.mul_add, mul_one] at hmul; omega

/-- Majority quantifier for `k ≥ 1` and `n ≥ 2` (outputting `false` on `n = 1`), built by
composing `majCSA` → `rippleAdd` → `rippleGeThreshold`. -/
private noncomputable def majGe2 {m k : ℕ} (hk : 1 ≤ k)
    {P : ∀ n, 0 < n → (Fin n → Bool) → (Fin (m + k) → Fin n) → Prop}
    (F : UniformBoolNC1MultiFamily (m + k) P) :
    UniformBoolNC1MultiFamily m (fun n hn x v =>
      2 ≤ n ∧ n ^ k / 2 < TC0Circuit.cardPred (fun xs : Fin k → Fin n =>
        P n hn x (Fin.append v xs))) :=
  let H := 2 * k + 2
  let W : ℕ → ℕ := fun n => k * bitWidth n + 1
  let T : ℕ → ℕ := fun n => n ^ k / 2 + 1
  let C := majCSA hk F
  let A := rippleAdd (H := H) (by omega) W k (k + 1) (fun _ _ => by dsimp only [W]; omega)
    (fun n hn => csaW_lt hn hk) (fun n _ => csaW_bound k n)
    (isCSAWFOM k) (isFO_isCSAWFOM k) (fun n hn w => realize_isCSAWFOM hn hk w) C
  let G := rippleGeThreshold (H := H) (by omega) W T k (k + 1) (fun _ _ => by dsimp only [W]; omega)
    (fun n hn => csaW_lt hn hk) (fun n _ => csaW_bound k n)
    (fun n hn => csaT_lt_two_pow_W hn) (fun n hn => csaT_lt hn hk)
    (isCSAWFOM k) (isFO_isCSAWFOM k) (fun n hn w => realize_isCSAWFOM hn hk w)
    (isMajThresholdFOM H k) (isFO_isMajThresholdFOM H k)
    (fun n hn t => realize_isMajThresholdFOM hn (by omega) (by omega) t) A
  { G with
    computes := fun n hn x v => (G.computes n hn x v).trans (and_congr_right fun hn2 => by
      let f : ℕ → Bool := fun idx =>
        if hv : validLeaf n k idx then
          @decide (P n hn x (Fin.append v (decodeLeaf n k idx hv))) (Classical.propDecidable _)
        else false
      let pair := csaNodePair (k * bitWidth n) f (k * bitWidth n) 1
      have hsum := csaNodePair_root_sum (k * bitWidth n) f
      have hcnt : (∑ idx ∈ Finset.range (2 ^ (k * bitWidth n)), boolToNat (f idx)) =
          TC0Circuit.cardPred (fun xs : Fin k → Fin n => P n hn x (Fin.append v xs)) := by
        rw [← count_validLeaf_eq_card hn2]
        refine Finset.sum_congr rfl fun idx _ => ?_
        by_cases hv : validLeaf n k idx
        · simp only [f, hv, ↓reduceDIte, boolToNat_eq]
        · simp only [f, hv, ↓reduceDIte, boolToNat_eq]
          rfl
      have hbd : bitStreamVal pair.1 (W n) + bitStreamVal pair.2 (W n) < 2 ^ (W n) := by
        have hle : (∑ idx ∈ Finset.range (2 ^ (k * bitWidth n)), boolToNat (f idx)) ≤
            2 ^ (k * bitWidth n) := by
          calc (∑ idx ∈ Finset.range (2 ^ (k * bitWidth n)), boolToNat (f idx))
              ≤ ∑ _idx ∈ Finset.range (2 ^ (k * bitWidth n)), 1 :=
                Finset.sum_le_sum fun idx _ => by cases f idx <;> decide
            _ = 2 ^ (k * bitWidth n) := by simp
        have hpos : 1 ≤ 2 ^ (k * bitWidth n) := Nat.one_le_pow _ _ (by decide)
        dsimp only [pair, W]; rw [hsum, pow_succ]; omega
      trans (T n ≤ bitStreamVal (rippleSumBit pair.1 pair.2) (W n))
      · refine iff_of_eq (congrArg (T n ≤ ·) (bitStreamVal_congr fun i hiW => ?_))
        have hi : i < n ^ H := lt_trans hiW (csaW_lt hn2 hk)
        have hri : lexRank (fun a : Fin H => Fin.append v (lexEquiv.symm ⟨i, hi⟩) (Fin.natAdd m a))
            = i := by
          have h1 : (fun a : Fin H => Fin.append v (lexEquiv.symm ⟨i, hi⟩) (Fin.natAdd m a)) =
              lexEquiv.symm ⟨i, hi⟩ := funext fun a => Fin.append_right _ _ a
          rw [h1]; change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
        simp only [hi, ↓reduceDIte]
        apply Bool.eq_iff_iff.mpr
        rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
        simp only [hri, hn2, hiW, true_and]
        refine iff_of_eq (congrArg (· = true) (rippleSumBit_congr (W := W n) ?_ ?_ hiW))
        · intro j hjW
          have hj : j < n ^ H := lt_trans hjW (csaW_lt hn2 hk)
          simp only [hj, ↓reduceDIte]
          apply Bool.eq_iff_iff.mpr
          rw [decide_eq_true_iff]
          dsimp only [H, W] at hjW ⊢
          have h2 : lexRank (fun a : Fin (2 * k + 2) => Fin.snoc (α := fun _ => Fin n)
              (Fin.append v (lexEquiv.symm ⟨j, hj⟩)) ⟨0, hn⟩
              (Fin.castSucc (Fin.natAdd m a))) = j := by
            have h' : (fun a : Fin (2 * k + 2) => Fin.snoc (α := fun _ => Fin n)
                (Fin.append v (lexEquiv.symm ⟨j, hj⟩)) ⟨0, hn⟩
                (Fin.castSucc (Fin.natAdd m a))) = lexEquiv.symm ⟨j, hj⟩ := funext fun a => by
              rw [Fin.snoc_castSucc, Fin.append_right]
            rw [h']; change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
          have h0lt : (⟨0, hn⟩ : Fin n).val < 2 := by dsimp; omega
          have h0ne : (⟨0, hn⟩ : Fin n).val ≠ 1 := by dsimp; omega
          simp only [Fin.append_left, h2, Fin.snoc_last, hjW, h0lt, h0ne, ↓reduceIte, true_and]
          refine iff_of_eq (congrArg (fun g => (csaNodePair (k * bitWidth n) g
              (k * bitWidth n) 1).1 j = true) (funext fun idx => ?_))
          by_cases hv : validLeaf n k idx
          · simp only [hv, ↓reduceDIte, f]
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_iff, Fin.snoc_castSucc, Fin.append_left]
          · simp only [hv, ↓reduceDIte, f]
        · intro j hjW
          have hj : j < n ^ H := lt_trans hjW (csaW_lt hn2 hk)
          simp only [hj, ↓reduceDIte]
          apply Bool.eq_iff_iff.mpr
          rw [decide_eq_true_iff]
          dsimp only [H, W] at hjW ⊢
          have h2 : lexRank (fun a : Fin (2 * k + 2) => Fin.snoc (α := fun _ => Fin n)
              (Fin.append v (lexEquiv.symm ⟨j, hj⟩)) ⟨1, by omega⟩
              (Fin.castSucc (Fin.natAdd m a))) = j := by
            have h' : (fun a : Fin (2 * k + 2) => Fin.snoc (α := fun _ => Fin n)
                (Fin.append v (lexEquiv.symm ⟨j, hj⟩)) ⟨1, by omega⟩
                (Fin.castSucc (Fin.natAdd m a))) = lexEquiv.symm ⟨j, hj⟩ :=
              funext fun a => by rw [Fin.snoc_castSucc, Fin.append_right]
            rw [h']; change (lexEquiv (lexEquiv.symm _)).val = _; rw [lexEquiv.apply_symm_apply]
          have h1lt : (⟨1, by omega⟩ : Fin n).val < 2 := by dsimp; omega
          simp only [Fin.append_left, h2, Fin.snoc_last, hjW, h1lt, ↓reduceIte, true_and]
          refine iff_of_eq (congrArg (fun g => (csaNodePair (k * bitWidth n) g
              (k * bitWidth n) 1).2 j = true) (funext fun idx => ?_))
          by_cases hv : validLeaf n k idx
          · simp only [hv, ↓reduceDIte, f]
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_iff, Fin.snoc_castSucc, Fin.append_left]
          · simp only [hv, ↓reduceDIte, f]
      · rw [rippleAdd_sum _ _ hbd, hsum, hcnt]
        dsimp only [T]; omega) }

/-- `k`-ary majority quantifier in DLOGTIME-uniform `NC¹` (`O(k * log n)` depth overhead). -/
noncomputable def maj {m k : ℕ}
    {P : ∀ n, 0 < n → (Fin n → Bool) → (Fin (m + k) → Fin n) → Prop}
    (F : UniformBoolNC1MultiFamily (m + k) P) :
    UniformBoolNC1MultiFamily m (fun n hn x v =>
      n ^ k / 2 < TC0Circuit.cardPred (fun xs : Fin k → Fin n => P n hn x (Fin.append v xs))) :=
  if hk : 1 ≤ k then
    let F1 := F.evalAtZeroTuple (k := k)
    let F2 := majGe2 hk F
    let G := iteSingleton F1 F2
    { G with
      computes := fun n hn x v => (G.computes n hn x v).trans (by
        by_cases hn1 : n = 1
        · simp only [hn1, ↓reduceIte]
          classical
          rw [TC0Circuit.cardPred_eq_filter_card]
          have huniq : ∀ xs : Fin k → Fin n, xs = fun _ => ⟨0, hn⟩ := fun xs =>
            funext fun i => Fin.ext (by have := (xs i).isLt; omega)
          have hpow : 1 ^ k / 2 = 0 := by rw [one_pow]; decide
          rw [hpow]
          constructor
          · intro hP
            exact Finset.card_pos.mpr
              ⟨fun _ => ⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩⟩
          · intro hpos
            obtain ⟨xs, hxs⟩ := Finset.card_pos.mp hpos
            have hP := (Finset.mem_filter.mp hxs).2
            rwa [huniq xs] at hP
        · have hn2 : 2 ≤ n := by omega
          simp [hn1, hn2]) }
  else
    let F0 := F.evalAtZeroTuple (k := k)
    { F0 with
      computes := fun n hn x v => (F0.computes n hn x v).trans (by
        have hk0 : k = 0 := by omega
        classical
        rw [TC0Circuit.cardPred_eq_filter_card]
        have huniq : ∀ xs : Fin k → Fin n, xs = fun _ => ⟨0, hn⟩ := fun xs =>
          funext fun i => absurd i.isLt (by omega)
        have hpow : n ^ k / 2 = 0 := by rw [hk0, pow_zero]; decide
        rw [hpow]
        constructor
        · intro hP
          exact Finset.card_pos.mpr
            ⟨fun _ => ⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩⟩
        · intro hpos
          obtain ⟨xs, hxs⟩ := Finset.card_pos.mp hpos
          have hP := (Finset.mem_filter.mp hxs).2
          rwa [huniq xs] at hP) }

/-! ### Compiling `FOMFormula (wordLanguage Bool)` to DLOGTIME-uniform `NC¹` -/

private theorem evalTermVar_append {m r n : ℕ} (v : Fin (m + r) → Fin n)
    (t : (relOrderedLanguage (wordLanguage Bool)).Term (Fin m ⊕ Fin r)) :
    Sum.elim (fun a => v (Fin.castAdd r a)) (fun j => v (Fin.natAdd m j))
      (Cslib.Logic.FO.termVar t) =
    v (Sum.elim (Fin.castAdd r) (Fin.natAdd m) (Cslib.Logic.FO.termVar t)) := by
  cases Cslib.Logic.FO.termVar t <;> rfl

/-- Compile any relational FO bounded formula over `(wordLanguage Bool, ≤, BIT)` into a
DLOGTIME-uniform `NC¹` circuit family. -/
noncomputable def ofBoundedWordFO {m : ℕ} :
    ∀ {r : ℕ} (φ : (relOrderedLanguage (wordLanguage Bool)).BoundedFormula (Fin m) r),
      UniformBoolNC1MultiFamily (m + r) (fun n _ x v =>
        let _ := wordStructOfFun n x
        φ.Realize (fun i => v (Fin.castAdd r i)) (fun j => v (Fin.natAdd m j)))
  | _, .falsum =>
      let F := ofPureFO (m := m + _) (.bot) FOMFormula.isFO_bot
      { F with
        computes := fun n hn x v => (F.computes n hn x v).trans (by simp [BoundedFormula.Realize]) }
  | r, .equal t₁ t₂ =>
      let idx₁ : Fin (m + r) :=
        Sum.elim (Fin.castAdd r) (Fin.natAdd m) (Cslib.Logic.FO.termVar t₁)
      let idx₂ : Fin (m + r) :=
        Sum.elim (Fin.castAdd r) (Fin.natAdd m) (Cslib.Logic.FO.termVar t₂)
      let F := ofPureFO (FOMFormula.eq idx₁ idx₂) (FOMFormula.isFO_eq _ _)
      { F with
        computes := fun n hn x v => (F.computes n hn x v).trans (by
          let _ := wordStructOfFun n x
          simp only [FOMFormula.realize_eq, BoundedFormula.Realize, Cslib.Logic.FO.realize_termVar,
            evalTermVar_append]
          rfl) }
  | r, .rel (l := l) R ts =>
      match R with
      | .inl R₁ =>
          match l, R₁, ts with
          | 2, .lt, ts =>
              let idx : Fin 2 → Fin (m + r) := fun i =>
                Sum.elim (Fin.castAdd r) (Fin.natAdd m) (Cslib.Logic.FO.termVar (ts i))
              let F := ofPureFO (FOMFormula.lt (idx 0) (idx 1)) (FOMFormula.isFO_lt _ _)
              { F with
                computes := fun n hn x v => (F.computes n hn x v).trans (by
                  let _ := wordStructOfFun n x
                  simp only [FOMFormula.realize_lt, BoundedFormula.Realize,
                    Cslib.Logic.FO.realize_termVar, evalTermVar_append]
                  rfl) }
          | 1, .letter true, ts =>
              let idx0 : Fin (m + r) :=
                Sum.elim (Fin.castAdd r) (Fin.natAdd m) (Cslib.Logic.FO.termVar (ts 0))
              let F := ofInput idx0
              { F with
                computes := fun n hn x v => (F.computes n hn x v).trans (by
                  let _ := wordStructOfFun n x
                  simp only [BoundedFormula.Realize, Cslib.Logic.FO.realize_termVar,
                    evalTermVar_append]
                  rfl) }
          | 1, .letter false, ts =>
              let idx0 : Fin (m + r) :=
                Sum.elim (Fin.castAdd r) (Fin.natAdd m) (Cslib.Logic.FO.termVar (ts 0))
              let F := (ofInput idx0).neg
              { F with
                computes := fun n hn x v => (F.computes n hn x v).trans (by
                  let _ := wordStructOfFun n x
                  simp only [BoundedFormula.Realize, Cslib.Logic.FO.realize_termVar,
                    evalTermVar_append]
                  change x (v idx0) ≠ true ↔ x (v idx0) = false
                  cases x (v idx0) <;> simp) }
      | .inr R₂ =>
          match l, R₂, ts with
          | 2, .le, ts =>
              let idx : Fin 2 → Fin (m + r) := fun i =>
                Sum.elim (Fin.castAdd r) (Fin.natAdd m) (Cslib.Logic.FO.termVar (ts i))
              let F := ofPureFO (FOMFormula.le (idx 0) (idx 1)) (FOMFormula.isFO_le _ _)
              { F with
                computes := fun n hn x v => (F.computes n hn x v).trans (by
                  let _ := wordStructOfFun n x
                  simp only [FOMFormula.realize_le, BoundedFormula.Realize,
                    Cslib.Logic.FO.realize_termVar, evalTermVar_append]
                  rfl) }
          | 2, .bit, ts =>
              let idx : Fin 2 → Fin (m + r) := fun i =>
                Sum.elim (Fin.castAdd r) (Fin.natAdd m) (Cslib.Logic.FO.termVar (ts i))
              let F := ofPureFO (FOMFormula.bit (idx 0) (idx 1)) (FOMFormula.isFO_bit _ _)
              { F with
                computes := fun n hn x v => (F.computes n hn x v).trans (by
                  let _ := wordStructOfFun n x
                  simp only [FOMFormula.realize_bit, BoundedFormula.Realize,
                    Cslib.Logic.FO.realize_termVar, evalTermVar_append]
                  rfl) }
  | _, .imp φ ψ =>
      let F := ((ofBoundedWordFO φ).conj (ofBoundedWordFO ψ).neg).neg
      { F with
        computes := fun n hn x v => (F.computes n hn x v).trans (by
          let _ := wordStructOfFun n x
          simp only [BoundedFormula.realize_imp, not_and, not_not]) }
  | r, .all φ =>
      let F := (ofBoundedWordFO φ).all
      { F with
        computes := fun n hn x v => (F.computes n hn x v).trans (by
          let _ := wordStructOfFun n x
          simp only [BoundedFormula.realize_all]
          refine forall_congr' fun a => ?_
          have h1 : (fun i : Fin m =>
              Fin.snoc (α := fun _ => Fin n) v a (Fin.castAdd (r + 1) i)) =
              fun i => v (Fin.castAdd r i) := by
            funext i
            have : Fin.castAdd (r + 1) i = Fin.castSucc (Fin.castAdd r i) := Fin.ext rfl
            rw [this, Fin.snoc_castSucc]
          have h2 : (fun j : Fin (r + 1) =>
              Fin.snoc (α := fun _ => Fin n) v a (Fin.natAdd m j)) =
              Fin.snoc (fun j => v (Fin.natAdd m j)) a := by
            funext j
            refine Fin.lastCases ?_ (fun j' => ?_) j
            · have : Fin.natAdd m (Fin.last r) = Fin.last (m + r) := Fin.ext rfl
              rw [this, Fin.snoc_last, Fin.snoc_last]
            · have : Fin.natAdd m (Fin.castSucc j') = Fin.castSucc (Fin.natAdd m j') := Fin.ext rfl
              rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc]
          rw [h1, h2]) }

private noncomputable def ofFOMWordAux :
    {Γ : List ℕ} → {α : Type} →
      (φ : Cslib.Logic.FO.Operator.Formula (relOrderedLanguage (wordLanguage Bool)) majShape Γ α) →
      (hΓ : Γ = []) → (m : ℕ) → (e : α ≃ Fin m) →
      UniformBoolNC1MultiFamily m (fun n _ x v =>
        let _ := wordStructOfFun n x
        FOMFormula.Realize (hΓ ▸ φ) (v ∘ e))
  | _, _, .ofFO φ, rfl, m, e =>
      let F := ofBoundedWordFO (φ.relabel e)
      { F with
        computes := fun n hn x v => (F.computes n hn x v).trans (by
          let _ := wordStructOfFun n x
          simp only [FOMFormula.realize_eq_opRealize, Cslib.Logic.FO.Operator.Formula.Realize]
          have h1 : (fun i : Fin m => v (Fin.castAdd 0 i)) = v := funext fun i => rfl
          have h2 : (fun j : Fin 0 => v (Fin.natAdd m j)) = Fin.elim0 :=
            funext fun j => j.elim0
          rw [h1, h2]
          exact Formula.realize_relabel (g := e) (φ := φ) (v := v)) }
  | _, _, .rel r _, rfl, _, _ => nomatch r
  | _, _, .neg φ, rfl, m, e => (ofFOMWordAux φ rfl m e).neg
  | _, _, .conj φ ψ, rfl, m, e =>
      (ofFOMWordAux φ rfl m e).conj (ofFOMWordAux ψ rfl m e)
  | _, _, .ex φ, rfl, m, e =>
      let e' : Option _ ≃ Fin (m + 1) :=
        (Equiv.optionCongr e).trans finSuccEquivLast.symm
      let F := (ofFOMWordAux φ rfl (m + 1) e').ex
      { F with
        computes := fun n hn x v => (F.computes n hn x v).trans (by
          let _ := wordStructOfFun n x
          refine exists_congr fun a => ?_
          have harg : Fin.snoc v a ∘ e' = fun o => Option.elim o a (v ∘ e) := by
            funext o
            cases o with
            | none => simp [e']
            | some y => simp [e']
          rw [harg]
          rfl) }
  | _, _, .op k body args, rfl, m, e =>
      let b0 : FOMFormula (wordLanguage Bool) (_ ⊕ Fin k) := body ⟨0, Nat.zero_lt_one⟩
      let e' : (_ ⊕ Fin k) ≃ Fin (m + k) :=
        (Equiv.sumCongr e (Equiv.refl _)).trans finSumFinEquiv
      let F := (ofFOMWordAux b0 rfl (m + k) e').maj
      { F with
        computes := fun n hn x v => (F.computes n hn x v).trans (by
          let _ := wordStructOfFun n x
          have hmaj :
              FOMFormula.Realize (Cslib.Logic.FO.Operator.Formula.op k body args) (v ∘ e) ↔
                (FOMFormula.maj k b0).Realize (v ∘ e) := by
            have : body = fun _ => b0 := funext fun i => by
              have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
                have hlt : i.val < 1 := i.isLt
                exact Nat.lt_one_iff.mp hlt)
              rw [hi]
            have hargs : args = Fin.elim0 := funext fun i => i.elim0
            simp only [FOMFormula.maj_eq, ← this, ← hargs]
          rw [hmaj, FOMFormula.realize_maj]
          classical
          rw [TC0Circuit.cardPred_eq_filter_card]
          have harg : ∀ xs : Fin k → Fin n,
              Fin.append v xs ∘ e' = Sum.elim (v ∘ e) xs := fun xs => by
            funext z
            cases z with
            | inl y => simp [e', Fin.append_left]
            | inr j => simp [e', Fin.append_right]
          simp_rw [harg]
          omega) }

/-- **Main compilation theorem (`FOM ⊆ DLOGTIME-uniform NC¹`)**: every FOM formula over binary word
structures compiles directly to a log-depth, polynomial-size, FO-uniform (= DLOGTIME-uniform)
fan-in-2 Boolean circuit family (`NC¹`). -/
noncomputable def ofFOMFormula {m : ℕ} (φ : FOMFormula (wordLanguage Bool) (Fin m)) :
    UniformBoolNC1MultiFamily m (fun n _ x v =>
      let _ := wordStructOfFun n x
      φ.Realize v) :=
  ofFOMWordAux φ rfl m (Equiv.refl _)

/-- Every FOM sentence over binary words decides a language in DLOGTIME-uniform `NC¹`. -/
theorem inUniformNC1_of_fomSentence (φ : FOMFormula (wordLanguage Bool) (Fin 0)) :
    InUniformNC1 (fun (n : ℕ) _ (x : Fin n → Bool) =>
      let _ := wordStructOfFun n x
      φ.Realize (Fin.elim0 : Fin 0 → Fin n)) :=
  ⟨{ ofFOMFormula φ with
      computes := fun n hn x v =>
        ((ofFOMFormula φ).computes n hn x v).trans (by
          have : v = Fin.elim0 := funext fun i => i.elim0
          rw [this]) }⟩

end UniformBoolNC1MultiFamily

end Papers.arxiv_1704_08705
