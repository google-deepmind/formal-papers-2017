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
# Compiling FOM Formulas to DLOGTIME-Uniform `TC⁰`

Compiles any `FOMFormula (wordLanguage Bool) (Fin m)` into a constant-depth, polynomial-size,
FO-uniform (= DLOGTIME-uniform) threshold circuit family (`UniformTC0MultiFamily.ofFOMFormula`),
establishing `FOM ⊆ DLOGTIME-uniform TC⁰` directly under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.WordMSO (wordLanguage WordRel)

namespace UniformTC0MultiFamily

private theorem evalTermVar_append {m r n : ℕ} (v : Fin (m + r) → Fin n)
    (t : (relOrderedLanguage (wordLanguage Bool)).Term (Fin m ⊕ Fin r)) :
    Sum.elim (fun a => v (Fin.castAdd r a)) (fun j => v (Fin.natAdd m j))
      (Cslib.Logic.FO.termVar t) =
    v (Sum.elim (Fin.castAdd r) (Fin.natAdd m) (Cslib.Logic.FO.termVar t)) := by
  cases Cslib.Logic.FO.termVar t <;> rfl

/-- Compile any relational FO bounded formula over `(wordLanguage Bool, ≤, BIT)` into a
DLOGTIME-uniform `TC⁰` circuit family. -/
noncomputable def ofBoundedWordFO {m : ℕ} :
    ∀ {r : ℕ} (φ : (relOrderedLanguage (wordLanguage Bool)).BoundedFormula (Fin m) r),
      UniformTC0MultiFamily (m + r) (fun n _ x v =>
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

/-- Structural-recursion helper compiling any `FOMFormula (wordLanguage Bool) (Fin m)` into a
DLOGTIME-uniform `TC⁰` circuit family. -/
private noncomputable def ofFOMWordAux :
    {Γ : List ℕ} → {α : Type} →
      (φ : Cslib.Logic.FO.Operator.Formula (relOrderedLanguage (wordLanguage Bool)) majShape Γ α) →
      (hΓ : Γ = []) → (m : ℕ) → (e : α ≃ Fin m) →
      UniformTC0MultiFamily m (fun n _ x v =>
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
          simp_rw [harg]) }

/-- **Main compilation theorem (`FOM ⊆ DLOGTIME-uniform TC⁰`)**: every FOM formula over binary word
structures compiles directly to a constant-depth, polynomial-size, FO-uniform (= DLOGTIME-uniform)
`TC⁰` circuit family. -/
noncomputable def ofFOMFormula {m : ℕ} (φ : FOMFormula (wordLanguage Bool) (Fin m)) :
    UniformTC0MultiFamily m (fun n _ x v =>
      let _ := wordStructOfFun n x
      φ.Realize v) :=
  ofFOMWordAux φ rfl m (Equiv.refl _)

/-- Every FOM sentence over binary words decides a language in DLOGTIME-uniform `TC⁰`. -/
theorem inUniformTC0_of_fomSentence (φ : FOMFormula (wordLanguage Bool) (Fin 0)) :
    InUniformTC0 (fun (n : ℕ) _ (x : Fin n → Bool) =>
      let _ := wordStructOfFun n x
      φ.Realize (Fin.elim0 : Fin 0 → Fin n)) :=
  ⟨{ ofFOMFormula φ with
      computes := fun n hn x v =>
        ((ofFOMFormula φ).computes n hn x v).trans (by
          have : v = Fin.elim0 := funext fun i => i.elim0
          rw [this]) }⟩

end UniformTC0MultiFamily

end Papers.arxiv_1704_08705
