module

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_1712_02466.Defs
public import Papers.arxiv_1712_02466.ExamplesCommon

import Mathlib.Logic.Equiv.Fintype

/-!
# Explicit Examples 1, 2, and 3 for Capacity-Achieving Coded PIR

Explicit construction and verification of Examples 1, 2, and 3 from Section 5.1 of the paper:
- **Example 1** (Figure 1): $M = 2, N = 3, K = 2, \tilde{L} = 3$ over $\mathbb{F}_2$
  ($L = 6, D = 10, \mathcal{R} = 3/5, \omega = 12$).
- **Example 2** (Figure 2): $M = 3, N = 3, K = 2, \tilde{L} = 9$ over $\mathbb{F}_2$
  ($L = 18, D = 38, \mathcal{R} = 9/19, \omega = 54$).
- **Example 3** (Figure 3): $M = 2, N = 5, K = 2, \tilde{L} = 5$ over $\mathbb{F}_5$
  ($L = 10, D = 14, \mathcal{R} = 5/7, \omega = 20$).

## Main declarations

- `example1PIRScheme`, `example1PIRScheme_subpacketization`, `example1PIRScheme_downloadSize`,
  `example1PIRScheme_pirRate`, `example1PIRScheme_isCapacityAchieving`,
  `example1PIRScheme_accessNumber`, `example1PIRScheme_condEntropy_01`: explicit verification of
  `Example 1` (Figure 1).
- `example2PIRScheme`, `example2PIRScheme_subpacketization`, `example2PIRScheme_downloadSize`,
  `example2PIRScheme_pirRate`, `example2PIRScheme_isCapacityAchieving`,
  `example2PIRScheme_accessNumber`: explicit verification of `Example 2` (Figure 2).
- `example3PIRScheme`, `example3PIRScheme_subpacketization`, `example3PIRScheme_downloadSize`,
  `example3PIRScheme_pirRate`, `example3PIRScheme_isCapacityAchieving`,
  `example3PIRScheme_accessNumber`: explicit verification of `Example 3` (Figure 3).

## Source correspondence

In `SCIS_coded_Scheme.tex` (`arXiv:1712.02466v3`):
- Section 5.1, Example 1 (Figure 1): `example1PIRScheme` and its properties.
- Section 5.1, Example 2 (Figure 2): `example2PIRScheme` and its properties.
- Section 5.1, Example 3 (Figure 3): `example3PIRScheme` and its properties.
-/

public section

open scoped BigOperators ENNReal Matrix Papers.arxiv_1712_02466
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_1712_02466

private abbrev fi {n : ℕ} (k : ℕ) (h : k < n := by decide) : Fin n := ⟨k, h⟩

/-! ### Example 1 (Figure 1): $M = 2, N = 3, K = 2, \tilde{L} = 3$ over $\mathbb{F}_2$ -/

section Example1

private abbrev ex1γ (i : Fin 3) : ℕ := Nat.casesOn i.1 4 (fun _ ↦ 3)

private def ex1Slot (θ : Fin 2) (i : Fin 3) (c : Fin (ex1γ i)) (j : Fin 2) : Option (Fin 3) :=
  match θ.1, i.1, c.1, j.1 with
  | 0, 0, 0, 0 => some 0 | 0, 0, 1, 0 => some 1
  | 0, 0, 2, 1 => some 0 | 0, 0, 3, 1 => some 1
  | 0, 1, 0, 0 => some 0 | 0, 1, 1, 1 => some 0
  | 0, 1, 2, 0 => some 2 | 0, 1, 2, 1 => some 1
  | 0, 2, 0, 0 => some 1 | 0, 2, 1, 1 => some 1
  | 0, 2, 2, 0 => some 2 | 0, 2, 2, 1 => some 0
  | 1, 0, 0, 0 => some 0 | 1, 0, 1, 0 => some 1
  | 1, 0, 2, 1 => some 0 | 1, 0, 3, 1 => some 1
  | 1, 1, 0, 0 => some 0 | 1, 1, 1, 1 => some 0
  | 1, 1, 2, 0 => some 1 | 1, 1, 2, 1 => some 2
  | 1, 2, 0, 0 => some 1 | 1, 2, 1, 1 => some 1
  | 1, 2, 2, 0 => some 0 | 1, 2, 2, 1 => some 2
  | _, _, _, _ => none

private lemma ex1Slot_inj : ∀ (θ : Fin 2) (i : Fin 3) (j : Fin 2) (c₁ c₂ : Fin (ex1γ i))
    (r : Fin 3), ex1Slot θ i c₁ j = some r → ex1Slot θ i c₂ j = some r → c₁ = c₂ := by
  intro θ i j c₁ c₂ r
  fin_cases θ <;> fin_cases i <;> fin_cases j <;> revert c₁ c₂ r <;> decide

private lemma ex1Slot_supp : ∀ (θ θ' : Fin 2) (i : Fin 3) (c : Fin (ex1γ i)) (j : Fin 2),
    (ex1Slot θ i c j).isSome = (ex1Slot θ' i c j).isSome := by
  intro θ θ' i c j
  fin_cases θ <;> fin_cases θ' <;> fin_cases i <;> revert c j <;> decide

private lemma ex1Slot_nonempty : ∀ (θ : Fin 2) (i : Fin 3) (c : Fin (ex1γ i)),
    ∃ j : Fin 2, (ex1Slot θ i c j).isSome := by
  intro θ i c
  fin_cases θ <;> fin_cases i <;> revert c <;> decide

private def ex1Cols (θ : Fin 2) (a : ∀ i : Fin 3, Matrix (Fin 1) (Fin (ex1γ i)) (ZMod 2))
    (idx : Fin 3) : Fin 2 → ZMod 2 :=
  let G := example32MDSGenerator
  let a0 := mdsDecodeTwo G 0 1 (a 0 0 (fi 0)) (a 1 0 (fi 0))
  let a1 := mdsDecodeTwo G 0 2 (a 0 0 (fi 1)) (a 2 0 (fi 0))
  let b0 := mdsDecodeTwo G 0 1 (a 0 0 (fi 2)) (a 1 0 (fi 1))
  let b1 := mdsDecodeTwo G 0 2 (a 0 0 (fi 3)) (a 2 0 (fi 1))
  match θ.1, idx.1 with
  | 0, 0 => a0 | 0, 1 => a1
  | 0, _ => mdsDecodeTwo G 1 2 (a 1 0 (fi 2) - dotCol G 1 b1) (a 2 0 (fi 2) - dotCol G 2 b0)
  | _, 0 => b0 | _, 1 => b1
  | _, _ => mdsDecodeTwo G 1 2 (a 1 0 (fi 2) - dotCol G 1 a1) (a 2 0 (fi 2) - dotCol G 2 a0)

private abbrev ex1Cond (a : ∀ i : Fin 3, Matrix (Fin 1) (Fin (ex1γ i)) (ZMod 2))
    (v : Fin 2 → Fin 3 → Fin 2 → ZMod 2) (θ : Fin 2) : Prop :=
  ∀ (i : Fin 3) (c : Fin (ex1γ i)), a i 0 c =
    ∑ j : Fin 2, (ex1Slot θ i c j).elim 0 fun idx ↦ dotCol example32MDSGenerator i (v j idx)

private lemma ex1_ha_1 {a : ∀ i : Fin 3, Matrix (Fin 1) (Fin (ex1γ i)) (ZMod 2)}
    {v : Fin 2 → Fin 3 → Fin 2 → ZMod 2} {θ : Fin 2} (ha : ex1Cond a v θ)
    (i : Fin 3) (c : Fin (ex1γ i)) (j₀ : Fin 2) (idx : Fin 3)
    (h : ∀ θ' j : Fin 2, ex1Slot θ' i c j = if j = j₀ then some idx else none := by decide) :
    a i 0 c = dotCol example32MDSGenerator i (v j₀ idx) := by
  have hi := ha i c; simp_rw [h θ] at hi
  fin_cases j₀ <;> simpa [Fin.sum_univ_two] using hi

private lemma ex1_ha_2 {a : ∀ i : Fin 3, Matrix (Fin 1) (Fin (ex1γ i)) (ZMod 2)}
    {v : Fin 2 → Fin 3 → Fin 2 → ZMod 2} {θ : Fin 2} (ha : ex1Cond a v θ)
    (i : Fin 3) (c : Fin (ex1γ i)) (idx₀ idx₁ : Fin 3)
    (h : ∀ j : Fin 2, ex1Slot θ i c j = if j = 0 then some idx₀ else some idx₁ := by decide) :
    a i 0 c = dotCol example32MDSGenerator i (v 0 idx₀) +
      dotCol example32MDSGenerator i (v 1 idx₁) := by
  have hi := ha i c; simp_rw [h] at hi; simpa [Fin.sum_univ_two] using hi

private lemma ex1Cols_eq (θ : Fin 2) (a : ∀ i : Fin 3, Matrix (Fin 1) (Fin (ex1γ i)) (ZMod 2))
    (v : Fin 2 → Fin 3 → Fin 2 → ZMod 2) (ha : ex1Cond a v θ) : ex1Cols θ a = v θ := by
  have d01 := example32_det_ne_zero 0 1 (by decide)
  have d02 := example32_det_ne_zero 0 2 (by decide)
  have d12 := example32_det_ne_zero 1 2 (by decide)
  have ha0 : mdsDecodeTwo example32MDSGenerator 0 1 (a 0 0 (fi 0)) (a 1 0 (fi 0)) = v 0 0 :=
    mdsDecodeTwo_eq d01 _ (ex1_ha_1 ha 0 (fi 0) 0 0) (ex1_ha_1 ha 1 (fi 0) 0 0)
  have ha1 : mdsDecodeTwo example32MDSGenerator 0 2 (a 0 0 (fi 1)) (a 2 0 (fi 0)) = v 0 1 :=
    mdsDecodeTwo_eq d02 _ (ex1_ha_1 ha 0 (fi 1) 0 1) (ex1_ha_1 ha 2 (fi 0) 0 1)
  have hb0 : mdsDecodeTwo example32MDSGenerator 0 1 (a 0 0 (fi 2)) (a 1 0 (fi 1)) = v 1 0 :=
    mdsDecodeTwo_eq d01 _ (ex1_ha_1 ha 0 (fi 2) 1 0) (ex1_ha_1 ha 1 (fi 1) 1 0)
  have hb1 : mdsDecodeTwo example32MDSGenerator 0 2 (a 0 0 (fi 3)) (a 2 0 (fi 1)) = v 1 1 :=
    mdsDecodeTwo_eq d02 _ (ex1_ha_1 ha 0 (fi 3) 1 1) (ex1_ha_1 ha 2 (fi 1) 1 1)
  ext idx k; fin_cases θ <;> fin_cases idx
  · change mdsDecodeTwo example32MDSGenerator 0 1 (a 0 0 (fi 0)) (a 1 0 (fi 0)) k = v 0 0 k
    exact congrFun ha0 k
  · change mdsDecodeTwo example32MDSGenerator 0 2 (a 0 0 (fi 1)) (a 2 0 (fi 0)) k = v 0 1 k
    exact congrFun ha1 k
  · change mdsDecodeTwo example32MDSGenerator 1 2
        (a 1 0 (fi 2) - dotCol example32MDSGenerator 1 (mdsDecodeTwo example32MDSGenerator 0 2
          (a 0 0 (fi 3)) (a 2 0 (fi 1))))
        (a 2 0 (fi 2) - dotCol example32MDSGenerator 2 (mdsDecodeTwo example32MDSGenerator 0 1
          (a 0 0 (fi 2)) (a 1 0 (fi 1)))) k = v 0 2 k
    rw [hb1, hb0]
    exact congrFun (mdsDecodeTwo_sub_eq d12 _ _ _
      (ex1_ha_2 ha 1 (fi 2) 2 1) (ex1_ha_2 ha 2 (fi 2) 2 0)) k
  · change mdsDecodeTwo example32MDSGenerator 0 1 (a 0 0 (fi 2)) (a 1 0 (fi 1)) k = v 1 0 k
    exact congrFun hb0 k
  · change mdsDecodeTwo example32MDSGenerator 0 2 (a 0 0 (fi 3)) (a 2 0 (fi 1)) k = v 1 1 k
    exact congrFun hb1 k
  · change mdsDecodeTwo example32MDSGenerator 1 2
        (a 1 0 (fi 2) - dotCol example32MDSGenerator 1 (mdsDecodeTwo example32MDSGenerator 0 2
          (a 0 0 (fi 1)) (a 2 0 (fi 0))))
        (a 2 0 (fi 2) - dotCol example32MDSGenerator 2 (mdsDecodeTwo example32MDSGenerator 0 1
          (a 0 0 (fi 0)) (a 1 0 (fi 0)))) k = v 1 2 k
    rw [ha1, ha0]
    exact congrFun (mdsDecodeTwo_sub_eq d12 _ _ _
      (by rw [add_comm]; exact ex1_ha_2 ha 1 (fi 2) 1 2)
      (by rw [add_comm]; exact ex1_ha_2 ha 2 (fi 2) 0 2)) k

private def ex1Table : PermQueryTable (ZMod 2) 2 3 2 3 where
  G := example32MDSGenerator
  hMDS := isMDSGeneratorMatrix_example32
  γ := ex1γ
  slot := ex1Slot
  slot_inj := ex1Slot_inj
  slot_supp := ex1Slot_supp
  slot_nonempty := ex1Slot_nonempty
  decode := fun θ a s ↦ reconstructCols (ex1Cols θ a) (s θ)
  decode_correct := fun θ w s ↦ reconstructCols_eq fun idx ↦
    congrFun (ex1Cols_eq θ
      (fun i ↦ ∑ j : Fin 2, codedBlock example32MDSGenerator w i j *
        permQueryMat (M := 2) ex1Slot θ s i j)
      (fun j idx k ↦ w j k (s j idx))
      (fun i c ↦ permQueryMat_mul_dotCol example32MDSGenerator ex1Slot θ s w i c))
      idx

/-- Linear coded PIR scheme for **Example 1** (Figure 1) with $M = 2, N = 3, K = 2,
\tilde{L} = 3$ over $\mathbb{F}_2$. -/
noncomputable def example1PIRScheme : LinearCodedPIRScheme (ZMod 2) 2 3 2 3 :=
  ex1Table.toLinearCodedPIRScheme

/-- Sub-packetization of `example1PIRScheme` equals $L = 6$. -/
theorem example1PIRScheme_subpacketization : example1PIRScheme.subpacketization = 6 := by
  rw [CodedPIRScheme.subpacketization_def]

/-- Download size of `example1PIRScheme` equals $D(\theta) = 10$ for every $\theta$. -/
theorem example1PIRScheme_downloadSize :
    ∀ θ : Fin 2, example1PIRScheme.downloadSize θ = 10 := fun θ ↦ by
  rw [example1PIRScheme, ex1Table.downloadSize_eq (by decide : 1 ≤ 2) θ]
  dsimp only [ex1Table]
  exact_mod_cast (by decide : ∑ i : Fin 3, ex1γ i = 10)

/-- PIR rate of `example1PIRScheme` equals $3 / 5$. -/
theorem example1PIRScheme_pirRate :
    ∀ θ : Fin 2, example1PIRScheme.pirRate θ = 3 / 5 := fun θ ↦ by
  rw [CodedPIRScheme.pirRate_def, example1PIRScheme_subpacketization,
    example1PIRScheme_downloadSize θ]; norm_num

/-- `example1PIRScheme` achieves the $[3, 2]$ coded PIR capacity $3 / 5$. -/
theorem example1PIRScheme_isCapacityAchieving : example1PIRScheme.IsCapacityAchieving := fun θ ↦ by
  rw [example1PIRScheme_pirRate θ, codedPIRCapacity_def]; norm_num [Fin.sum_univ_two]

/-- Access number of `example1PIRScheme` equals $\omega = 12$. -/
theorem example1PIRScheme_accessNumber : example1PIRScheme.accessNumber = 12 := by
  rw [example1PIRScheme, ex1Table.accessNumber_eq (by decide : 0 < 2)]
  dsimp only [ex1Table]; decide

/-- Conditional answer entropy on servers $\{0, 1\}$ given $(\mathcal{W}_\emptyset, \mathcal{Q})$
in `example1PIRScheme` for $\theta = 0$ equals $7$. -/
theorem example1PIRScheme_condEntropy_01 :
    condEntropyBaseQ (ZMod 2)
      (fun ω (i : ↥({0, 1} : Finset (Fin 3))) ↦ example1PIRScheme.A_rv 0 i.1 ω)
      (fun ω ↦ (fun j : ↥(∅ : Finset (Fin 2)) ↦ example1PIRScheme.W j.1 ω,
        example1PIRScheme.Q_all ω)) example1PIRScheme.P = 7 := by
  rw [example1PIRScheme]
  refine ex1Table.condEntropyBaseQ_A_empty_eq_of_surjective 0 {0, 1} (fun s y ↦ ?_) ?_
  · let y0 : Matrix (Fin 1) (Fin 4) (ZMod 2) := y ⟨0, by decide⟩
    let y1 : Matrix (Fin 1) (Fin 3) (ZMod 2) := y ⟨1, by decide⟩
    let w0Col : Fin 3 → Fin 2 → ZMod 2 := fun r ↦
      match r.1 with
      | 0 => ![y0 0 (fi 0), y1 0 (fi 0)]
      | 1 => ![y0 0 (fi 1), 0]
      | _ => ![0, y1 0 (fi 2)]
    let w1Col : Fin 3 → Fin 2 → ZMod 2 := fun r ↦
      match r.1 with
      | 0 => ![y0 0 (fi 2), y1 0 (fi 1)]
      | 1 => ![y0 0 (fi 3), 0]
      | _ => ![0, 0]
    let w : Fin 2 → Matrix (Fin 2) (Fin 3) (ZMod 2) := fun j ↦
      if j = 0 then Matrix.of fun k r ↦ w0Col ((s 0).symm r) k
      else Matrix.of fun k r ↦ w1Col ((s 1).symm r) k
    have h0 : permQueryLin example32MDSGenerator ex1Slot 0 s 0 w = y0 := by
      ext r c; obtain rfl : r = 0 := Subsingleton.elim r 0
      rw [permQueryLin_apply_zero]
      fin_cases c <;>
        simp [ex1Slot, Fin.sum_univ_two, w, w0Col, w1Col, example32MDSGenerator_apply]
    have h1 : permQueryLin example32MDSGenerator ex1Slot 0 s 1 w = y1 := by
      ext r c; obtain rfl : r = 0 := Subsingleton.elim r 0
      rw [permQueryLin_apply_zero]
      fin_cases c <;>
        simp [ex1Slot, Fin.sum_univ_two, w, w0Col, w1Col, example32MDSGenerator_apply]
    refine ⟨w, funext fun ⟨i, hi⟩ ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hmem
    · exact h0
    · rcases Finset.mem_singleton.mp hmem with rfl; exact h1
  · simp only [Fintype.card_pi, Finset.univ_eq_attach]
    rw [Finset.prod_attach ({0, 1} : Finset (Fin 3))
      (fun i ↦ Fintype.card (Matrix (Fin 1) (Fin (ex1Table.γ i)) (ZMod 2))),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
    change Fintype.card (Fin 1 → Fin 4 → ZMod 2) * Fintype.card (Fin 1 → Fin 3 → ZMod 2) =
      Fintype.card (ZMod 2) ^ 7
    simp [Fintype.card_pi]

end Example1

/-! ### Example 2 (Figure 2): $M = 3, N = 3, K = 2, \tilde{L} = 9$ over $\mathbb{F}_2$ -/

section Example2

private abbrev ex2γ (i : Fin 3) : ℕ := Nat.casesOn i.1 12 (fun _ ↦ 13)

private def ex2Slot0 (i : Fin 3) (c : Fin (ex2γ i)) (j : Fin 3) : Option (Fin 9) :=
  match i.1, c.1, j.1 with
  | 0, 0, 0 => some 0 | 0, 1, 0 => some 1
  | 0, 2, 1 => some 0 | 0, 3, 1 => some 1
  | 0, 4, 2 => some 0 | 0, 5, 2 => some 1
  | 0, 6, 0 => some 4 | 0, 6, 1 => some 2
  | 0, 7, 0 => some 5 | 0, 7, 1 => some 3
  | 0, 8, 0 => some 6 | 0, 8, 2 => some 2
  | 0, 9, 0 => some 7 | 0, 9, 2 => some 3
  | 0, 10, 1 => some 4 | 0, 10, 2 => some 4
  | 0, 11, 1 => some 5 | 0, 11, 2 => some 5
  | 1, 0, 0 => some 0 | 1, 1, 0 => some 2 | 1, 2, 0 => some 3
  | 1, 3, 1 => some 0 | 1, 4, 1 => some 2 | 1, 5, 1 => some 3
  | 1, 6, 2 => some 0 | 1, 7, 2 => some 2 | 1, 8, 2 => some 3
  | 1, 9, 0 => some 4 | 1, 9, 1 => some 1
  | 1, 10, 0 => some 6 | 1, 10, 2 => some 1
  | 1, 11, 1 => some 4 | 1, 11, 2 => some 4
  | 1, 12, 0 => some 8 | 1, 12, 1 => some 5 | 1, 12, 2 => some 5
  | 2, 0, 0 => some 1 | 2, 1, 0 => some 2 | 2, 2, 0 => some 3
  | 2, 3, 1 => some 1 | 2, 4, 1 => some 2 | 2, 5, 1 => some 3
  | 2, 6, 2 => some 1 | 2, 7, 2 => some 2 | 2, 8, 2 => some 3
  | 2, 9, 0 => some 5 | 2, 9, 1 => some 0
  | 2, 10, 0 => some 7 | 2, 10, 2 => some 0
  | 2, 11, 1 => some 5 | 2, 11, 2 => some 5
  | 2, 12, 0 => some 8 | 2, 12, 1 => some 4 | 2, 12, 2 => some 4
  | _, _, _ => none

private def ex2ColPerm : Fin 3 → ∀ i : Fin 3, Equiv.Perm (Fin (ex2γ i))
  | 0, _ => 1
  | 1, 0 => Equiv.swap (fi 0) (fi 2) * Equiv.swap (fi 1) (fi 3) *
      Equiv.swap (fi 8) (fi 10) * Equiv.swap (fi 9) (fi 11)
  | 1, 1 => Equiv.swap (fi 0) (fi 3) * Equiv.swap (fi 1) (fi 4) *
      Equiv.swap (fi 2) (fi 5) * Equiv.swap (fi 10) (fi 11)
  | 1, 2 => Equiv.swap (fi 0) (fi 3) * Equiv.swap (fi 1) (fi 4) *
      Equiv.swap (fi 2) (fi 5) * Equiv.swap (fi 10) (fi 11)
  | 2, 0 => Equiv.swap (fi 0) (fi 4) * Equiv.swap (fi 1) (fi 5) *
      Equiv.swap (fi 6) (fi 10) * Equiv.swap (fi 7) (fi 11)
  | 2, 1 => Equiv.swap (fi 0) (fi 6) * Equiv.swap (fi 1) (fi 7) *
      Equiv.swap (fi 2) (fi 8) * Equiv.swap (fi 9) (fi 11)
  | 2, 2 => Equiv.swap (fi 0) (fi 6) * Equiv.swap (fi 1) (fi 7) *
      Equiv.swap (fi 2) (fi 8) * Equiv.swap (fi 9) (fi 11)

private def ex2Slot (θ : Fin 3) (i : Fin 3) (c : Fin (ex2γ i)) (j : Fin 3) : Option (Fin 9) :=
  ex2Slot0 i (ex2ColPerm θ i c) (Equiv.swap 0 θ j)

private lemma ex2Slot0_inj : ∀ (i : Fin 3) (j : Fin 3) (c₁ c₂ : Fin (ex2γ i)) (r : Fin 9),
    ex2Slot0 i c₁ j = some r → ex2Slot0 i c₂ j = some r → c₁ = c₂ := by
  intro i j c₁ c₂ r h₁ h₂
  have hne : ∀ a b : Fin (ex2γ i), a ≠ b → (ex2Slot0 i a j).isSome →
      ex2Slot0 i a j ≠ ex2Slot0 i b j := by
    fin_cases i <;> fin_cases j <;> decide
  by_contra hc; exact hne c₁ c₂ hc (by simp [h₁]) (h₁.trans h₂.symm)

private lemma ex2Slot_inj : ∀ (θ : Fin 3) (i : Fin 3) (j : Fin 3) (c₁ c₂ : Fin (ex2γ i))
    (r : Fin 9), ex2Slot θ i c₁ j = some r → ex2Slot θ i c₂ j = some r → c₁ = c₂ :=
  fun θ i j _ _ r h₁ h₂ ↦
    (ex2ColPerm θ i).injective (ex2Slot0_inj i (Equiv.swap 0 θ j) _ _ r h₁ h₂)

private lemma ex2Slot_supp : ∀ (θ θ' : Fin 3) (i : Fin 3) (c : Fin (ex2γ i)) (j : Fin 3),
    (ex2Slot θ i c j).isSome = (ex2Slot θ' i c j).isSome := by
  have h0 : ∀ (θ : Fin 3) (i : Fin 3) (c : Fin (ex2γ i)) (j : Fin 3),
      (ex2Slot θ i c j).isSome = (ex2Slot 0 i c j).isSome := by
    intro θ i c j
    fin_cases θ <;> fin_cases i <;> revert c j <;> decide
  intro θ θ' i c j; rw [h0 θ i c j, h0 θ' i c j]

private lemma ex2Slot_nonempty : ∀ (θ : Fin 3) (i : Fin 3) (c : Fin (ex2γ i)),
    ∃ j : Fin 3, (ex2Slot θ i c j).isSome := by
  have h0 : ∀ (i : Fin 3) (c : Fin (ex2γ i)), ∃ j : Fin 3, (ex2Slot 0 i c j).isSome := by
    decide
  intro θ i c; obtain ⟨j, hj⟩ := h0 i c; exact ⟨j, by rwa [ex2Slot_supp θ 0 i c j]⟩

private def ex2Cols0 (a : ∀ i : Fin 3, Matrix (Fin 1) (Fin (ex2γ i)) (ZMod 2))
    (idx : Fin 9) : Fin 2 → ZMod 2 :=
  let G := example32MDSGenerator
  let b0 := mdsDecodeTwo G 0 1 (a 0 0 (fi 2)) (a 1 0 (fi 3))
  let b1 := mdsDecodeTwo G 0 2 (a 0 0 (fi 3)) (a 2 0 (fi 3))
  let b2 := mdsDecodeTwo G 1 2 (a 1 0 (fi 4)) (a 2 0 (fi 4))
  let b3 := mdsDecodeTwo G 1 2 (a 1 0 (fi 5)) (a 2 0 (fi 5))
  let c0 := mdsDecodeTwo G 0 1 (a 0 0 (fi 4)) (a 1 0 (fi 6))
  let c1 := mdsDecodeTwo G 0 2 (a 0 0 (fi 5)) (a 2 0 (fi 6))
  let c2 := mdsDecodeTwo G 1 2 (a 1 0 (fi 7)) (a 2 0 (fi 7))
  let c3 := mdsDecodeTwo G 1 2 (a 1 0 (fi 8)) (a 2 0 (fi 8))
  let bc4 := mdsDecodeTwo G 0 1 (a 0 0 (fi 10)) (a 1 0 (fi 11))
  let bc5 := mdsDecodeTwo G 0 2 (a 0 0 (fi 11)) (a 2 0 (fi 11))
  match idx.1 with
  | 0 => mdsDecodeTwo G 0 1 (a 0 0 (fi 0)) (a 1 0 (fi 0))
  | 1 => mdsDecodeTwo G 0 2 (a 0 0 (fi 1)) (a 2 0 (fi 0))
  | 2 => mdsDecodeTwo G 1 2 (a 1 0 (fi 1)) (a 2 0 (fi 1))
  | 3 => mdsDecodeTwo G 1 2 (a 1 0 (fi 2)) (a 2 0 (fi 2))
  | 4 => mdsDecodeTwo G 0 1 (a 0 0 (fi 6) - dotCol G 0 b2) (a 1 0 (fi 9) - dotCol G 1 b1)
  | 5 => mdsDecodeTwo G 0 2 (a 0 0 (fi 7) - dotCol G 0 b3) (a 2 0 (fi 9) - dotCol G 2 b0)
  | 6 => mdsDecodeTwo G 0 1 (a 0 0 (fi 8) - dotCol G 0 c2) (a 1 0 (fi 10) - dotCol G 1 c1)
  | 7 => mdsDecodeTwo G 0 2 (a 0 0 (fi 9) - dotCol G 0 c3) (a 2 0 (fi 10) - dotCol G 2 c0)
  | _ => mdsDecodeTwo G 1 2 (a 1 0 (fi 12) - dotCol G 1 bc5) (a 2 0 (fi 12) - dotCol G 2 bc4)

private abbrev ex2Cond (a : ∀ i : Fin 3, Matrix (Fin 1) (Fin (ex2γ i)) (ZMod 2))
    (v : Fin 3 → Fin 9 → Fin 2 → ZMod 2) : Prop :=
  ∀ (i : Fin 3) (c : Fin (ex2γ i)), a i 0 c =
    ∑ j : Fin 3, (ex2Slot0 i c j).elim 0 fun idx ↦ dotCol example32MDSGenerator i (v j idx)

private lemma ex2_ha_1 {a : ∀ i : Fin 3, Matrix (Fin 1) (Fin (ex2γ i)) (ZMod 2)}
    {v : Fin 3 → Fin 9 → Fin 2 → ZMod 2} (ha : ex2Cond a v)
    (i : Fin 3) (c : Fin (ex2γ i)) (j₀ : Fin 3) (idx : Fin 9)
    (h : ∀ j : Fin 3, ex2Slot0 i c j = if j = j₀ then some idx else none := by decide) :
    a i 0 c = dotCol example32MDSGenerator i (v j₀ idx) := by
  have hi := ha i c; simp_rw [h] at hi
  fin_cases j₀ <;> simpa [Fin.sum_univ_three] using hi

private lemma ex2_ha_2 {a : ∀ i : Fin 3, Matrix (Fin 1) (Fin (ex2γ i)) (ZMod 2)}
    {v : Fin 3 → Fin 9 → Fin 2 → ZMod 2} (ha : ex2Cond a v)
    (i : Fin 3) (c : Fin (ex2γ i)) (idx₀ : Fin 9) (j₁ : Fin 3) (idx₁ : Fin 9)
    (hj : 0 ≠ j₁ := by decide)
    (h : ∀ j : Fin 3, ex2Slot0 i c j =
      if j = 0 then some idx₀ else if j = j₁ then some idx₁ else none := by decide) :
    a i 0 c = dotCol example32MDSGenerator i (v 0 idx₀) +
      dotCol example32MDSGenerator i (v j₁ idx₁) := by
  have hi := ha i c; simp_rw [h] at hi
  fin_cases j₁
  · exact absurd rfl hj
  · simpa [Fin.sum_univ_three] using hi
  · simpa [Fin.sum_univ_three] using hi

private lemma ex2_ha_12 {a : ∀ i : Fin 3, Matrix (Fin 1) (Fin (ex2γ i)) (ZMod 2)}
    {v : Fin 3 → Fin 9 → Fin 2 → ZMod 2} (ha : ex2Cond a v)
    (i : Fin 3) (c : Fin (ex2γ i)) (idx : Fin 9)
    (h : ∀ j : Fin 3, ex2Slot0 i c j = if j = 0 then none else some idx := by decide) :
    a i 0 c = dotCol example32MDSGenerator i (fun k ↦ v 1 idx k + v 2 idx k) := by
  have hi := ha i c; simp_rw [h] at hi
  simpa [Fin.sum_univ_three, dotCol_add] using hi

private lemma ex2_ha_3 {a : ∀ i : Fin 3, Matrix (Fin 1) (Fin (ex2γ i)) (ZMod 2)}
    {v : Fin 3 → Fin 9 → Fin 2 → ZMod 2} (ha : ex2Cond a v)
    (i : Fin 3) (c : Fin (ex2γ i)) (idx₀ idx₁ : Fin 9)
    (h : ∀ j : Fin 3, ex2Slot0 i c j = if j = 0 then some idx₀ else some idx₁ := by decide) :
    a i 0 c = dotCol example32MDSGenerator i (v 0 idx₀) +
      dotCol example32MDSGenerator i (fun k ↦ v 1 idx₁ k + v 2 idx₁ k) := by
  have hi := ha i c; simp_rw [h] at hi
  simpa [Fin.sum_univ_three, dotCol_add, add_assoc] using hi

private lemma ex2Cols0_eq (a : ∀ i : Fin 3, Matrix (Fin 1) (Fin (ex2γ i)) (ZMod 2))
    (v : Fin 3 → Fin 9 → Fin 2 → ZMod 2) (ha : ex2Cond a v) : ex2Cols0 a = v 0 := by
  let G := example32MDSGenerator
  have d01 := example32_det_ne_zero 0 1 (by decide)
  have d02 := example32_det_ne_zero 0 2 (by decide)
  have d12 := example32_det_ne_zero 1 2 (by decide)
  have hb0 : mdsDecodeTwo G 0 1 (a 0 0 (fi 2)) (a 1 0 (fi 3)) = v 1 0 :=
    mdsDecodeTwo_eq d01 _ (ex2_ha_1 ha 0 (fi 2) 1 0) (ex2_ha_1 ha 1 (fi 3) 1 0)
  have hb1 : mdsDecodeTwo G 0 2 (a 0 0 (fi 3)) (a 2 0 (fi 3)) = v 1 1 :=
    mdsDecodeTwo_eq d02 _ (ex2_ha_1 ha 0 (fi 3) 1 1) (ex2_ha_1 ha 2 (fi 3) 1 1)
  have hb2 : mdsDecodeTwo G 1 2 (a 1 0 (fi 4)) (a 2 0 (fi 4)) = v 1 2 :=
    mdsDecodeTwo_eq d12 _ (ex2_ha_1 ha 1 (fi 4) 1 2) (ex2_ha_1 ha 2 (fi 4) 1 2)
  have hb3 : mdsDecodeTwo G 1 2 (a 1 0 (fi 5)) (a 2 0 (fi 5)) = v 1 3 :=
    mdsDecodeTwo_eq d12 _ (ex2_ha_1 ha 1 (fi 5) 1 3) (ex2_ha_1 ha 2 (fi 5) 1 3)
  have hc0 : mdsDecodeTwo G 0 1 (a 0 0 (fi 4)) (a 1 0 (fi 6)) = v 2 0 :=
    mdsDecodeTwo_eq d01 _ (ex2_ha_1 ha 0 (fi 4) 2 0) (ex2_ha_1 ha 1 (fi 6) 2 0)
  have hc1 : mdsDecodeTwo G 0 2 (a 0 0 (fi 5)) (a 2 0 (fi 6)) = v 2 1 :=
    mdsDecodeTwo_eq d02 _ (ex2_ha_1 ha 0 (fi 5) 2 1) (ex2_ha_1 ha 2 (fi 6) 2 1)
  have hc2 : mdsDecodeTwo G 1 2 (a 1 0 (fi 7)) (a 2 0 (fi 7)) = v 2 2 :=
    mdsDecodeTwo_eq d12 _ (ex2_ha_1 ha 1 (fi 7) 2 2) (ex2_ha_1 ha 2 (fi 7) 2 2)
  have hc3 : mdsDecodeTwo G 1 2 (a 1 0 (fi 8)) (a 2 0 (fi 8)) = v 2 3 :=
    mdsDecodeTwo_eq d12 _ (ex2_ha_1 ha 1 (fi 8) 2 3) (ex2_ha_1 ha 2 (fi 8) 2 3)
  have hbc4 : mdsDecodeTwo G 0 1 (a 0 0 (fi 10)) (a 1 0 (fi 11)) =
      fun k ↦ v 1 4 k + v 2 4 k :=
    mdsDecodeTwo_eq d01 _ (ex2_ha_12 ha 0 (fi 10) 4) (ex2_ha_12 ha 1 (fi 11) 4)
  have hbc5 : mdsDecodeTwo G 0 2 (a 0 0 (fi 11)) (a 2 0 (fi 11)) =
      fun k ↦ v 1 5 k + v 2 5 k :=
    mdsDecodeTwo_eq d02 _ (ex2_ha_12 ha 0 (fi 11) 5) (ex2_ha_12 ha 2 (fi 11) 5)
  ext idx k; fin_cases idx <;> dsimp [ex2Cols0]
  · exact congrFun (mdsDecodeTwo_eq d01 _ (ex2_ha_1 ha 0 (fi 0) 0 0) (ex2_ha_1 ha 1 (fi 0) 0 0)) k
  · exact congrFun (mdsDecodeTwo_eq d02 _ (ex2_ha_1 ha 0 (fi 1) 0 1) (ex2_ha_1 ha 2 (fi 0) 0 1)) k
  · exact congrFun (mdsDecodeTwo_eq d12 _ (ex2_ha_1 ha 1 (fi 1) 0 2) (ex2_ha_1 ha 2 (fi 1) 0 2)) k
  · exact congrFun (mdsDecodeTwo_eq d12 _ (ex2_ha_1 ha 1 (fi 2) 0 3) (ex2_ha_1 ha 2 (fi 2) 0 3)) k
  · rw [hb2, hb1]; exact congrFun (mdsDecodeTwo_sub_eq d01 _ _ _
      (ex2_ha_2 ha 0 (fi 6) 4 1 2) (ex2_ha_2 ha 1 (fi 9) 4 1 1)) k
  · rw [hb3, hb0]; exact congrFun (mdsDecodeTwo_sub_eq d02 _ _ _
      (ex2_ha_2 ha 0 (fi 7) 5 1 3) (ex2_ha_2 ha 2 (fi 9) 5 1 0)) k
  · rw [hc2, hc1]; exact congrFun (mdsDecodeTwo_sub_eq d01 _ _ _
      (ex2_ha_2 ha 0 (fi 8) 6 2 2) (ex2_ha_2 ha 1 (fi 10) 6 2 1)) k
  · rw [hc3, hc0]; exact congrFun (mdsDecodeTwo_sub_eq d02 _ _ _
      (ex2_ha_2 ha 0 (fi 9) 7 2 3) (ex2_ha_2 ha 2 (fi 10) 7 2 0)) k
  · rw [hbc5, hbc4]; exact congrFun (mdsDecodeTwo_sub_eq d12 _ _ _
      (ex2_ha_3 ha 1 (fi 12) 8 5) (ex2_ha_3 ha 2 (fi 12) 8 4)) k

private def ex2Decode0 (a : ∀ i : Fin 3, Matrix (Fin 1) (Fin (ex2γ i)) (ZMod 2))
    (s : Fin 3 → Equiv.Perm (Fin 9)) : Matrix (Fin 2) (Fin 9) (ZMod 2) :=
  reconstructCols (ex2Cols0 a) (s 0)

private lemma ex2Decode0_correct
    (w : Fin 3 → Matrix (Fin 2) (Fin 9) (ZMod 2)) (s : Fin 3 → Equiv.Perm (Fin 9)) :
    ex2Decode0 (fun i ↦ ∑ j : Fin 3, codedBlock example32MDSGenerator w i j *
      permQueryMat (M := 3) (fun _ ↦ ex2Slot0) 0 s i j) s = w 0 :=
  reconstructCols_eq fun idx ↦ congrFun (ex2Cols0_eq
    (fun i ↦ ∑ j : Fin 3, codedBlock example32MDSGenerator w i j *
      permQueryMat (M := 3) (fun _ ↦ ex2Slot0) 0 s i j)
    (fun j idx k ↦ w j k (s j idx))
    (fun i c ↦ permQueryMat_mul_dotCol example32MDSGenerator (fun _ ↦ ex2Slot0) 0 s w i c))
    idx

private def ex2Table : PermQueryTable (ZMod 2) 3 3 2 9 where
  G := example32MDSGenerator
  hMDS := isMDSGeneratorMatrix_example32
  γ := ex2γ
  slot := ex2Slot
  slot_inj := ex2Slot_inj
  slot_supp := ex2Slot_supp
  slot_nonempty := ex2Slot_nonempty
  decode := fun θ a s ↦
    ex2Decode0 (fun i ↦ Matrix.of fun _ c ↦ a i 0 ((ex2ColPerm θ i).symm c))
      (fun j ↦ s (Equiv.swap 0 θ j))
  decode_correct := fun θ w s ↦
    decode_via_colPerm (by decide : 0 < 3) example32MDSGenerator ex2Slot0 ex2ColPerm ex2Decode0
      ex2Decode0_correct θ w s

/-- Linear coded PIR scheme for **Example 2** (Figure 2) with $M = 3, N = 3, K = 2,
\tilde{L} = 9$ over $\mathbb{F}_2$. -/
noncomputable def example2PIRScheme : LinearCodedPIRScheme (ZMod 2) 3 3 2 9 :=
  ex2Table.toLinearCodedPIRScheme

/-- Sub-packetization of `example2PIRScheme` equals $L = 18$. -/
theorem example2PIRScheme_subpacketization : example2PIRScheme.subpacketization = 18 := by
  rw [CodedPIRScheme.subpacketization_def]

/-- Download size of `example2PIRScheme` equals $D(\theta) = 38$ for every $\theta$. -/
theorem example2PIRScheme_downloadSize :
    ∀ θ : Fin 3, example2PIRScheme.downloadSize θ = 38 := fun θ ↦ by
  rw [example2PIRScheme, ex2Table.downloadSize_eq (by decide : 1 ≤ 2) θ]
  dsimp only [ex2Table]
  exact_mod_cast (by decide : ∑ i : Fin 3, ex2γ i = 38)

/-- PIR rate of `example2PIRScheme` equals $9 / 19$. -/
theorem example2PIRScheme_pirRate :
    ∀ θ : Fin 3, example2PIRScheme.pirRate θ = 9 / 19 := fun θ ↦ by
  rw [CodedPIRScheme.pirRate_def, example2PIRScheme_subpacketization,
    example2PIRScheme_downloadSize θ]; norm_num

/-- `example2PIRScheme` achieves the $[3, 2]$ coded PIR capacity $9 / 19$ for $M = 3$. -/
theorem example2PIRScheme_isCapacityAchieving : example2PIRScheme.IsCapacityAchieving := fun θ ↦ by
  rw [example2PIRScheme_pirRate θ, codedPIRCapacity_def]; norm_num [Fin.sum_univ_three]

/-- Access number of `example2PIRScheme` equals $\omega = 54$. -/
theorem example2PIRScheme_accessNumber : example2PIRScheme.accessNumber = 54 := by
  rw [example2PIRScheme, ex2Table.accessNumber_eq (by decide : 0 < 3)]
  dsimp only [ex2Table]; decide

end Example2

/-! ### Example 3 (Figure 3): $M = 2, N = 5, K = 2, \tilde{L} = 5$ over $\mathbb{F}_5$ -/

section Example3

private abbrev ex3γ (i : Fin 5) : ℕ :=
  Nat.casesOn i.1 2 (fun n ↦ Nat.casesOn n 2 (fun m ↦ Nat.casesOn m 2 (fun _ ↦ 4)))

private def ex3Slot0 (i : Fin 5) (c : Fin (ex3γ i)) (j : Fin 2) : Option (Fin 5) :=
  match i.1, c.1, j.1 with
  | 0, 0, 0 => some 2 | 0, 0, 1 => some 0 | 0, 1, 0 => some 3 | 0, 1, 1 => some 1
  | 1, 0, 0 => some 2 | 1, 0, 1 => some 0 | 1, 1, 0 => some 4 | 1, 1, 1 => some 1
  | 2, 0, 0 => some 3 | 2, 0, 1 => some 0 | 2, 1, 0 => some 4 | 2, 1, 1 => some 1
  | 3, 0, 0 => some 0 | 3, 1, 0 => some 1 | 3, 2, 1 => some 0 | 3, 3, 1 => some 1
  | 4, 0, 0 => some 0 | 4, 1, 0 => some 1 | 4, 2, 1 => some 0 | 4, 3, 1 => some 1
  | _, _, _ => none

private def ex3ColPerm : Fin 2 → ∀ i : Fin 5, Equiv.Perm (Fin (ex3γ i))
  | 0, _ => 1
  | 1, 0 => 1
  | 1, 1 => 1
  | 1, 2 => 1
  | 1, 3 => Equiv.swap (fi 0) (fi 2) * Equiv.swap (fi 1) (fi 3)
  | 1, 4 => Equiv.swap (fi 0) (fi 2) * Equiv.swap (fi 1) (fi 3)

private def ex3Slot (θ : Fin 2) (i : Fin 5) (c : Fin (ex3γ i)) (j : Fin 2) : Option (Fin 5) :=
  ex3Slot0 i (ex3ColPerm θ i c) (Equiv.swap 0 θ j)

private lemma ex3Slot0_inj : ∀ (i : Fin 5) (j : Fin 2) (c₁ c₂ : Fin (ex3γ i)) (r : Fin 5),
    ex3Slot0 i c₁ j = some r → ex3Slot0 i c₂ j = some r → c₁ = c₂ := by
  intro i j c₁ c₂ r h₁ h₂
  have hne : ∀ a b : Fin (ex3γ i), a ≠ b → (ex3Slot0 i a j).isSome →
      ex3Slot0 i a j ≠ ex3Slot0 i b j := by
    fin_cases i <;> fin_cases j <;> decide
  by_contra hc; exact hne c₁ c₂ hc (by simp [h₁]) (h₁.trans h₂.symm)

private lemma ex3Slot_inj : ∀ (θ : Fin 2) (i : Fin 5) (j : Fin 2) (c₁ c₂ : Fin (ex3γ i))
    (r : Fin 5), ex3Slot θ i c₁ j = some r → ex3Slot θ i c₂ j = some r → c₁ = c₂ :=
  fun θ i j _ _ r h₁ h₂ ↦
    (ex3ColPerm θ i).injective (ex3Slot0_inj i (Equiv.swap 0 θ j) _ _ r h₁ h₂)

private lemma ex3Slot_supp : ∀ (θ θ' : Fin 2) (i : Fin 5) (c : Fin (ex3γ i)) (j : Fin 2),
    (ex3Slot θ i c j).isSome = (ex3Slot θ' i c j).isSome := by
  intro θ θ' i c j
  fin_cases θ <;> fin_cases θ' <;> fin_cases i <;> revert c j <;> decide

private lemma ex3Slot_nonempty : ∀ (θ : Fin 2) (i : Fin 5) (c : Fin (ex3γ i)),
    ∃ j : Fin 2, (ex3Slot θ i c j).isSome := by
  intro θ i c
  fin_cases θ <;> fin_cases i <;> revert c <;> decide

private def ex3Cols0 (a : ∀ i : Fin 5, Matrix (Fin 1) (Fin (ex3γ i)) (ZMod 5))
    (idx : Fin 5) : Fin 2 → ZMod 5 :=
  let G := example52MDSGenerator
  let b0 := mdsDecodeTwo G 3 4 (a 3 0 (fi 2)) (a 4 0 (fi 2))
  let b1 := mdsDecodeTwo G 3 4 (a 3 0 (fi 3)) (a 4 0 (fi 3))
  match idx.1 with
  | 0 => mdsDecodeTwo G 3 4 (a 3 0 (fi 0)) (a 4 0 (fi 0))
  | 1 => mdsDecodeTwo G 3 4 (a 3 0 (fi 1)) (a 4 0 (fi 1))
  | 2 => mdsDecodeTwo G 0 1 (a 0 0 (fi 0) - dotCol G 0 b0) (a 1 0 (fi 0) - dotCol G 1 b0)
  | 3 => mdsDecodeTwo G 0 2 (a 0 0 (fi 1) - dotCol G 0 b1) (a 2 0 (fi 0) - dotCol G 2 b0)
  | _ => mdsDecodeTwo G 1 2 (a 1 0 (fi 1) - dotCol G 1 b1) (a 2 0 (fi 1) - dotCol G 2 b1)

private lemma ex3Cols0_eq (a : ∀ i : Fin 5, Matrix (Fin 1) (Fin (ex3γ i)) (ZMod 5))
    (v : Fin 2 → Fin 5 → Fin 2 → ZMod 5)
    (ha : ∀ (i : Fin 5) (c : Fin (ex3γ i)), a i 0 c =
      ∑ j : Fin 2, (ex3Slot0 i c j).elim 0 fun idx ↦ dotCol example52MDSGenerator i (v j idx)) :
    ex3Cols0 a = v 0 := by
  let G := example52MDSGenerator
  have hb0 : mdsDecodeTwo G 3 4 (a 3 0 (fi 2)) (a 4 0 (fi 2)) = v 1 0 :=
    mdsDecodeTwo_eq (example52_det_ne_zero 3 4 (by decide)) _
      (by simpa [ex3Slot0, Fin.sum_univ_two] using ha 3 (fi 2))
      (by simpa [ex3Slot0, Fin.sum_univ_two] using ha 4 (fi 2))
  have hb1 : mdsDecodeTwo G 3 4 (a 3 0 (fi 3)) (a 4 0 (fi 3)) = v 1 1 :=
    mdsDecodeTwo_eq (example52_det_ne_zero 3 4 (by decide)) _
      (by simpa [ex3Slot0, Fin.sum_univ_two] using ha 3 (fi 3))
      (by simpa [ex3Slot0, Fin.sum_univ_two] using ha 4 (fi 3))
  ext idx k; fin_cases idx <;> dsimp [ex3Cols0]
  · exact congrFun (mdsDecodeTwo_eq (example52_det_ne_zero 3 4 (by decide)) _
      (by simpa [ex3Slot0, Fin.sum_univ_two] using ha 3 (fi 0))
      (by simpa [ex3Slot0, Fin.sum_univ_two] using ha 4 (fi 0))) k
  · exact congrFun (mdsDecodeTwo_eq (example52_det_ne_zero 3 4 (by decide)) _
      (by simpa [ex3Slot0, Fin.sum_univ_two] using ha 3 (fi 1))
      (by simpa [ex3Slot0, Fin.sum_univ_two] using ha 4 (fi 1))) k
  · rw [hb0]
    exact congrFun (mdsDecodeTwo_sub_eq (example52_det_ne_zero 0 1 (by decide)) _ _ _
      (by simpa [ex3Slot0, Fin.sum_univ_two] using ha 0 (fi 0))
      (by simpa [ex3Slot0, Fin.sum_univ_two] using ha 1 (fi 0))) k
  · rw [hb1, hb0]
    exact congrFun (mdsDecodeTwo_sub_eq (example52_det_ne_zero 0 2 (by decide)) _ _ _
      (by simpa [ex3Slot0, Fin.sum_univ_two] using ha 0 (fi 1))
      (by simpa [ex3Slot0, Fin.sum_univ_two] using ha 2 (fi 0))) k
  · rw [hb1]
    exact congrFun (mdsDecodeTwo_sub_eq (example52_det_ne_zero 1 2 (by decide)) _ _ _
      (by simpa [ex3Slot0, Fin.sum_univ_two] using ha 1 (fi 1))
      (by simpa [ex3Slot0, Fin.sum_univ_two] using ha 2 (fi 1))) k

private def ex3Decode0 (a : ∀ i : Fin 5, Matrix (Fin 1) (Fin (ex3γ i)) (ZMod 5))
    (s : Fin 2 → Equiv.Perm (Fin 5)) : Matrix (Fin 2) (Fin 5) (ZMod 5) :=
  reconstructCols (ex3Cols0 a) (s 0)

private lemma ex3Decode0_correct
    (w : Fin 2 → Matrix (Fin 2) (Fin 5) (ZMod 5)) (s : Fin 2 → Equiv.Perm (Fin 5)) :
    ex3Decode0 (fun i ↦ ∑ j : Fin 2, codedBlock example52MDSGenerator w i j *
      permQueryMat (M := 2) (fun _ ↦ ex3Slot0) 0 s i j) s = w 0 :=
  reconstructCols_eq fun idx ↦ congrFun (ex3Cols0_eq
    (fun i ↦ ∑ j : Fin 2, codedBlock example52MDSGenerator w i j *
      permQueryMat (M := 2) (fun _ ↦ ex3Slot0) 0 s i j)
    (fun j idx k ↦ w j k (s j idx))
    (fun i c ↦ permQueryMat_mul_dotCol example52MDSGenerator (fun _ ↦ ex3Slot0) 0 s w i c))
    idx

private def ex3Table : PermQueryTable (ZMod 5) 2 5 2 5 where
  G := example52MDSGenerator
  hMDS := isMDSGeneratorMatrix_example52
  γ := ex3γ
  slot := ex3Slot
  slot_inj := ex3Slot_inj
  slot_supp := ex3Slot_supp
  slot_nonempty := ex3Slot_nonempty
  decode := fun θ a s ↦
    ex3Decode0 (fun i ↦ Matrix.of fun _ c ↦ a i 0 ((ex3ColPerm θ i).symm c))
      (fun j ↦ s (Equiv.swap 0 θ j))
  decode_correct := fun θ w s ↦
    decode_via_colPerm (by decide : 0 < 2) example52MDSGenerator ex3Slot0 ex3ColPerm ex3Decode0
      ex3Decode0_correct θ w s

/-- Linear coded PIR scheme for **Example 3** (Figure 3) with $M = 2, N = 5, K = 2,
\tilde{L} = 5$ over $\mathbb{F}_5$. -/
noncomputable def example3PIRScheme : LinearCodedPIRScheme (ZMod 5) 2 5 2 5 :=
  ex3Table.toLinearCodedPIRScheme

/-- Sub-packetization of `example3PIRScheme` equals $L = 10$. -/
theorem example3PIRScheme_subpacketization : example3PIRScheme.subpacketization = 10 := by
  rw [CodedPIRScheme.subpacketization_def]

/-- Download size of `example3PIRScheme` equals $D(\theta) = 14$ for every $\theta$. -/
theorem example3PIRScheme_downloadSize :
    ∀ θ : Fin 2, example3PIRScheme.downloadSize θ = 14 := fun θ ↦ by
  rw [example3PIRScheme, ex3Table.downloadSize_eq (by decide : 1 ≤ 2) θ]
  dsimp only [ex3Table]
  exact_mod_cast (by decide : ∑ i : Fin 5, ex3γ i = 14)

/-- PIR rate of `example3PIRScheme` equals $5 / 7$. -/
theorem example3PIRScheme_pirRate :
    ∀ θ : Fin 2, example3PIRScheme.pirRate θ = 5 / 7 := fun θ ↦ by
  rw [CodedPIRScheme.pirRate_def, example3PIRScheme_subpacketization,
    example3PIRScheme_downloadSize θ]; norm_num

/-- `example3PIRScheme` achieves the $[5, 2]$ coded PIR capacity $5 / 7$. -/
theorem example3PIRScheme_isCapacityAchieving : example3PIRScheme.IsCapacityAchieving := fun θ ↦ by
  rw [example3PIRScheme_pirRate θ, codedPIRCapacity_def]; norm_num [Fin.sum_univ_two]

/-- Access number of `example3PIRScheme` equals $\omega = 20$. -/
theorem example3PIRScheme_accessNumber : example3PIRScheme.accessNumber = 20 := by
  rw [example3PIRScheme, ex3Table.accessNumber_eq (by decide : 0 < 2)]
  dsimp only [ex3Table]; decide

end Example3

end Papers.arxiv_1712_02466
