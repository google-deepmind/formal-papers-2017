module

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_1712_02466.Defs

import Papers.arxiv_1712_02466.CapacityConverse
import Papers.arxiv_1712_02466.ExamplesCommon
import Papers.arxiv_1712_02466.Examples

/-!
# Boundary-Case Counterexamples for Coded PIR

Compiling counterexamples under standard Lean axioms showing that two auxiliary statements in
`SCIS_coded_Scheme.tex` (`arXiv:1712.02466v3`) require minor additional boundary hypotheses
documented in `README.md` (`## Formalization Notes`) and added in our sharp repairs:
- `lemma5_empty_counterexample`: `Lemma 5` (Eq. (21), `SCIS_coded_Scheme.tex:263-268`) fails when
  $\Lambda = \emptyset$, shown on `example1PIRScheme` ($M = 2, N = 3, K = 2$).
- `proposition2_M1_counterexample`: `Proposition 2` (Eq. (26), `SCIS_coded_Scheme.tex:321-334`)
  fails when $M = 1$, shown via a single-record $[2, 1]$ linear capacity-achieving scheme over
  $\mathbb{F}_2$ satisfying `IsSubQueryRankInvariant`.

## Main declarations

- `lemma5_empty_counterexample`: counterexample to unguarded `Lemma 5` (Eq. (21)) at
  $\Lambda = \emptyset$.
- `proposition2_M1_counterexample`: counterexample to unguarded `Proposition 2` (Eq. (26))
  at $M = 1$.

## Source correspondence

In `SCIS_coded_Scheme.tex` (`arXiv:1712.02466v3`):
- Section 3.1, Lemma 5 (Eq. (21)): `lemma5_empty_counterexample`.
- Section 3.2, Proposition 2 (Eq. (26)): `proposition2_M1_counterexample`.

## Formalization notes

1. `Lemma 5` (Eq. (21), `SCIS_coded_Scheme.tex:263-268`) omits `Λ.Nonempty`, which is used on
   line `:279` when choosing $\theta' \in \Lambda$ and fails for $\Lambda = \emptyset$
   (`lemma5_empty_counterexample`).
2. `Proposition 2` (Eq. (26), `SCIS_coded_Scheme.tex:321-334`) omits $M \ge 2$ when deriving
   $\mathrm{rank}(\tilde{Q}_{\theta,\theta}^\Gamma) = \frac{KL}{N}$ from `Lemma 5` with
   $\Lambda = \bar{\theta}$, which fails for $M = 1$ (`proposition2_M1_counterexample`).
-/

public section

open scoped BigOperators ENNReal Matrix Papers.arxiv_1712_02466
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_1712_02466

/-! ### Boundary counterexample to unguarded Lemma 5 (Eq. (21)) at $\Lambda = \emptyset$ -/

section Lemma5Counterexample

/-- Counterexample showing that `Lemma 5` (Eq. (21)) fails for $\Lambda = \emptyset$:
for `example1PIRScheme` with $\theta = 0$ and $\Gamma = \{0, 1\}$,
$H_q(\mathcal{A}_0^{\{0,1\}} \mid \mathcal{W}_\emptyset, \mathcal{Q}) = 7 \neq
\frac{2}{3} H_q(\mathcal{A}_0^{[3]} \mid \mathcal{W}_\emptyset, \mathcal{Q})$. -/
theorem lemma5_empty_counterexample :
    ∃ (P_sch : CodedPIRScheme (ZMod 2) 2 3 2 3) (θ : Fin 2) (Γ : Finset (Fin 3)),
      P_sch.IsCapacityAchieving ∧ Γ.card = 2 ∧ θ ∉ (∅ : Finset (Fin 2)) ∧
      condEntropyBaseQ (ZMod 2) (fun ω (i : ↥Γ) ↦ P_sch.A_rv θ i.1 ω)
        (fun ω ↦ (fun j : ↥(∅ : Finset (Fin 2)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P ≠
        ((2 : ℝ) / (3 : ℝ)) *
          condEntropyBaseQ (ZMod 2) (fun ω (i : Fin 3) ↦ P_sch.A_rv θ i ω)
            (fun ω ↦ (fun j : ↥(∅ : Finset (Fin 2)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω))
            P_sch.P := by
  refine ⟨example1PIRScheme.toCodedPIRScheme, 0, {0, 1},
    example1PIRScheme_isCapacityAchieving, by decide, Finset.notMem_empty 0, ?_⟩
  have hLHS : condEntropyBaseQ (ZMod 2)
      (fun ω (i : ↥({0, 1} : Finset (Fin 3))) ↦ example1PIRScheme.A_rv 0 i.1 ω)
      (fun ω ↦ (fun j : ↥(∅ : Finset (Fin 2)) ↦ example1PIRScheme.W j.1 ω,
        example1PIRScheme.Q_all ω)) example1PIRScheme.P = 7 :=
    example1PIRScheme_condEntropy_01
  have hRHS_le : condEntropyBaseQ (ZMod 2) (fun ω (i : Fin 3) ↦ example1PIRScheme.A_rv 0 i ω)
      (fun ω ↦ (fun j : ↥(∅ : Finset (Fin 2)) ↦ example1PIRScheme.W j.1 ω,
        example1PIRScheme.Q_all ω)) example1PIRScheme.P ≤ 10 := by
    have h1 := condEntropyBaseQ_le_entropyBaseQ (ZMod 2) (by decide : 2 ≤ Fintype.card (ZMod 2))
      (U := fun ω (i : Fin 3) ↦ example1PIRScheme.A_rv 0 i ω)
      (V := fun ω ↦ (fun j : ↥(∅ : Finset (Fin 2)) ↦ example1PIRScheme.W j.1 ω,
        example1PIRScheme.Q_all ω))
      (P := example1PIRScheme.P) Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable
    have h2 := entropyBaseQ_pi_le_sum (F := ZMod 2) (by decide : 2 ≤ Fintype.card (ZMod 2))
      (U := fun (i : Fin 3) ω ↦ example1PIRScheme.A_rv 0 i ω) example1PIRScheme.P
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
    have hd := example1PIRScheme_downloadSize 0
    rw [CodedPIRScheme.downloadSize_def] at hd
    exact h1.trans (h2.trans_eq hd)
  rw [hLHS]; linarith

end Lemma5Counterexample

/-! ### Boundary counterexample to unguarded `Proposition 2` (Eq. (26)) at $M = 1$ -/

section Proposition2M1Counterexample

private def singleRep21Generator : Matrix (Fin 1) (Fin 2) (ZMod 2) :=
  Matrix.of fun _ _ ↦ 1

private lemma isMDSGeneratorMatrix_singleRep21 :
    IsMDSGeneratorMatrix singleRep21Generator := by
  classical
  refine (isMDSGeneratorMatrix_iff_linearIndepOn_col (by decide : 1 ≤ 1)
    singleRep21Generator).mpr ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc k
    fin_cases k
    simpa [singleRep21Generator] using congrFun hc 0
  · intro s hs
    have hcard : s.toFinset.card = 1 := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]; exact hs
    rcases Finset.card_eq_one.mp hcard with ⟨i, hs_eq⟩
    have hs_set : s = ({i} : Set (Fin 2)) := by
      ext x; simpa using Finset.ext_iff.mp hs_eq x
    rw [hs_set, linearIndepOn_singleton_iff]
    intro h0
    simpa [singleRep21Generator] using congrFun h0 0

private abbrev m1Repγ (i : Fin 2) : ℕ := Nat.casesOn i.1 1 (fun _ ↦ 0)

private def m1RepSlot (_ : Fin 1) (i : Fin 2) (_ : Fin (m1Repγ i)) (_ : Fin 1) :
    Option (Fin 1) :=
  match i.1 with
  | 0 => some 0
  | _ => none

private def m1RepTable : PermQueryTable (ZMod 2) 1 2 1 1 where
  G := singleRep21Generator
  hMDS := isMDSGeneratorMatrix_singleRep21
  γ := m1Repγ
  slot := m1RepSlot
  slot_inj _ i _ c₁ c₂ _ _ _ := by
    fin_cases i
    · exact Subsingleton.elim c₁ c₂
    · exact c₁.elim0
  slot_supp θ θ' i c j := by obtain rfl : θ = θ' := Subsingleton.elim θ θ'; rfl
  slot_nonempty _ i c := by
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact c.elim0
  decode _ a _ := Matrix.of fun _ _ ↦ a 0 0 ⟨0, by decide⟩
  decode_correct θ w s := by
    obtain rfl : θ = 0 := Subsingleton.elim θ 0
    ext r c; obtain rfl : r = 0 := Subsingleton.elim r 0
    obtain rfl : c = 0 := Subsingleton.elim c 0
    dsimp only [Matrix.of_apply]
    have hm := permQueryMat_mul_eq singleRep21Generator m1RepSlot 0 s w 0 ⟨0, by decide⟩
    simpa [m1RepSlot, singleRep21Generator, Subsingleton.elim (s 0 0) 0] using hm

/-- Counterexample showing that `Proposition 2` (Eq. (26)) fails when $M = 1$: for
$M = 1, N = 2, K = 1, \tilde{L} = 1$ over $\mathbb{F}_2$, there exists a linear capacity-achieving
coded PIR scheme satisfying `IsSubQueryRankInvariant` and an active seed `s` with
$\mathrm{rank}(\tilde{Q}_{0, \{0\}}^{\{0\}}(s)) = 1 \ne \frac{1 \cdot 1}{2}$. -/
theorem proposition2_M1_counterexample :
    ∃ (L_sch : LinearCodedPIRScheme (ZMod 2) 1 2 1 1) (θ : Fin 1)
      (Γ : Finset (Fin 2)) (s : L_sch.Seed),
      L_sch.IsCapacityAchieving ∧ L_sch.IsSubQueryRankInvariant ∧ Γ.card = 1 ∧
      L_sch.pS s ≠ 0 ∧
      ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s) {θ} Γ).rank : ℝ) ≠
        ((1 : ℝ) / (2 : ℝ)) * (L_sch.subpacketization : ℝ) := by
  let L_sch := m1RepTable.toLinearCodedPIRScheme
  obtain ⟨s₀, _⟩ := L_sch.pS.support_nonempty
  have hcap : L_sch.IsCapacityAchieving := fun θ ↦ by
    have hd : L_sch.downloadSize θ = 1 := by
      rw [m1RepTable.downloadSize_eq (by decide : 1 ≤ 1) θ]
      dsimp only [m1RepTable]
      exact_mod_cast (by decide : ∑ i : Fin 2, m1Repγ i = 1)
    rw [CodedPIRScheme.pirRate_def, CodedPIRScheme.subpacketization_def, hd,
      codedPIRCapacity_def]
    norm_num
  have hinv : L_sch.IsSubQueryRankInvariant := fun θ Λ Γ s₁ s₂ _ _ ↦ by
    rw [m1RepTable.subsingleton_seed.elim s₁ s₂]
  have hp : L_sch.pS s₀ ≠ 0 := m1RepTable.toLinearCodedPIRScheme_pS_ne_zero s₀
  refine ⟨L_sch, 0, {0}, s₀, hcap, hinv, by decide, hp, ?_⟩
  let row₀ : ({(0 : Fin 1)} : Finset (Fin 1)) × (Fin 1 × Fin 1) :=
    (⟨0, Finset.mem_singleton_self 0⟩, (0, 0))
  have hγ0 : L_sch.γ 0 = 1 := by
    rw [m1RepTable.toLinearCodedPIRScheme_γ]; rfl
  let col₀ : Σ i : ({(0 : Fin 2)} : Finset (Fin 2)), Fin (L_sch.γ i.1) :=
    ⟨⟨0, Finset.mem_singleton_self 0⟩, ⟨0, by rw [hγ0]; exact Nat.zero_lt_one⟩⟩
  have hent : subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat 0 s₀) {0} {0} row₀ col₀ = 1 := by
    rw [subQueryMatrix_apply, m1RepTable.toLinearCodedPIRScheme_G,
      m1RepTable.toLinearCodedPIRScheme_queryMat_apply_of_subsingleton 0 s₀ 0 0 0 col₀.2
        ⟨0, by dsimp [m1RepTable]; decide⟩ rfl]
    simp [m1RepTable, m1RepSlot, singleRep21Generator, row₀, col₀]
  have hrk_pos : 0 < (subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat 0 s₀) {0} {0}).rank := by
    classical
    by_contra h0
    let A := subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat 0 s₀) {0} {0}
    have hfr : Module.finrank (ZMod 2) ↥A.mulVecLin.range = 0 := Nat.eq_zero_of_not_pos h0
    have hbot := Submodule.finrank_eq_zero.mp hfr
    have hv : A.mulVecLin (Pi.single col₀ 1) ∈ (⊥ : Submodule (ZMod 2) _) :=
      hbot ▸ Set.mem_range_self _
    have h0v := congrFun ((Submodule.mem_bot (ZMod 2)).mp hv) row₀
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single, MulOpposite.op_one,
      one_smul, Matrix.col_apply, Pi.zero_apply] at h0v
    exact one_ne_zero (hent.symm.trans h0v)
  have hrk_real : (1 : ℝ) ≤
      ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat 0 s₀) {0} {0}).rank : ℝ) := by
    exact_mod_cast hrk_pos
  intro heq
  rw [CodedPIRScheme.subpacketization_def] at heq
  norm_num at heq
  linarith

end Proposition2M1Counterexample

end Papers.arxiv_1712_02466
