module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linda Anticoli, Carla Piazza, Leonardo
   Taglialegne, Paolo Zuliani, "Verifying Quantum Programs: From Quipper to QPMC",
   arXiv:1708.06312, https://arxiv.org/abs/1708.06312. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1708_06312.LayeredCircuit

/-!
# Normal Form and Strong Normal Form Transformations (Lemmas `NF` and `SNF`)

Formalization of Lemma `NF` (`main.tex:495-510`), Lemma `SNF` (`main.tex:514-527`), and the
generalized-SWAP vs. binary-SWAP gate-count bounds of Section 3.3 (`main.tex:602-608`) from
Anticoli, Piazza, Taglialegne, and Zuliani, *Verifying Quantum Programs: From Quipper to QPMC*
(`arXiv:1708.06312`).

## Main definitions

* `Papers.arxiv_1708_06312.QuantumCircuit.numUnitary`: number of unitary nodes in a circuit `C`.
* `Papers.arxiv_1708_06312.toNormalForm`: constructive Normal-Form transformation replacing each
  `d`-qubit gate `U` by `U ⊗ I_{k - d}` along a topological order (`main.tex:505-508`).
* `Papers.arxiv_1708_06312.toSNFBinarySwapOfNF` / `toSNFGenSwapOfNF`: constructive SNF
  transformations on a Normal-Form circuit using binary 2-qubit SWAP gates (`O(n * k^2)`) or
  generalized SWAP gates (`2n + 1`, `O(n)`).
* `Papers.arxiv_1708_06312.toSNFBinarySwap` / `toSNFGenSwap`: full two-stage `C → NF → SNF`
  circuit normalization pipelines used by Section 3.3 (`main.tex:590-608`).

## Main results

* `Papers.arxiv_1708_06312.lemma_NF`: every `QuantumCircuit` is equivalent to a circuit in
  Normal Form (`main.tex:495-498`).
* `Papers.arxiv_1708_06312.lemma_SNF`: every Normal-Form circuit is equivalent to an SNF circuit
  built with binary 2-qubit SWAP gates (`main.tex:514-516`).
* `Papers.arxiv_1708_06312.lemma_SNF_genSwap`: generalized-SWAP variant of Lemma `SNF`
  (`main.tex:606-607`).
* `Papers.arxiv_1708_06312.toSNFBinarySwap_length_le` and
  `Papers.arxiv_1708_06312.toSNFGenSwap_length`: explicit gate-count bounds matching
  Section 3.3 (`main.tex:602-608`).

## References

* L. Anticoli, C. Piazza, L. Taglialegne, P. Zuliani,
  *Verifying Quantum Programs: From Quipper to QPMC*, arXiv:1708.06312 (2017).
-/

public section

namespace Papers.arxiv_1708_06312

open Cslib.Quantum

section LemmaNFAndSNF

variable {k h : ℕ} {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Extend any injection `e : Fin d ↪ Fin k` (`d ≤ k`) to a full wire permutation
`Equiv.Perm (Fin k)` agreeing with `e` on the first `d` wires (`main.tex:505`). -/
private noncomputable def extendEmbedding {d : ℕ} (hd : d ≤ k) (e : Fin d ↪ Fin k) :
    Equiv.Perm (Fin k) := by
  classical
  let A := {x : Fin k // x.1 < d}
  let B := {y : Fin k // ∃ j : Fin d, e j = y}
  let eAB : A ≃ B :=
    { toFun := fun x => ⟨e ⟨x.1.1, x.2⟩, ⟨⟨x.1.1, x.2⟩, rfl⟩⟩
      invFun := fun y =>
        let j := Classical.choose y.2
        ⟨Fin.castLE hd j, j.2⟩
      left_inv := fun x => by
        apply Subtype.ext
        dsimp only
        apply Fin.ext
        have hspec :=
          Classical.choose_spec (⟨⟨x.1.1, x.2⟩, rfl⟩ : ∃ j : Fin d, e j = e ⟨x.1.1, x.2⟩)
        simpa only [Fin.val_castLE] using congrArg Fin.val (e.injective hspec)
      right_inv := fun y => by
        apply Subtype.ext
        exact Classical.choose_spec y.2 }
  have hcard : Fintype.card {x : Fin k // ¬x.1 < d} =
      Fintype.card {y : Fin k // ¬∃ j : Fin d, e j = y} := by
    have h1 := Fintype.card_subtype_compl (fun x : Fin k => x.1 < d)
    have h2 := Fintype.card_subtype_compl (fun y : Fin k => ∃ j : Fin d, e j = y)
    have heq : Fintype.card {x : Fin k // x.1 < d} =
        Fintype.card {y : Fin k // ∃ j : Fin d, e j = y} := Fintype.card_congr eAB
    omega
  let eC : {x : Fin k // ¬x.1 < d} ≃ {y : Fin k // ¬∃ j : Fin d, e j = y} :=
    Fintype.equivOfCardEq hcard
  exact
    { toFun := fun x =>
        if hx : x.1 < d then (eAB ⟨x, hx⟩).1 else (eC ⟨x, hx⟩).1
      invFun := fun y =>
        if hy : ∃ j : Fin d, e j = y then (eAB.symm ⟨y, hy⟩).1 else (eC.symm ⟨y, hy⟩).1
      left_inv := fun x => by
        by_cases hx : x.1 < d
        · simp only [hx, dite_true]
          have hy : ∃ j : Fin d, e j = (eAB ⟨x, hx⟩).1 := (eAB ⟨x, hx⟩).2
          rw [dite_eq_left hy]
          exact congrArg Subtype.val (eAB.symm_apply_apply ⟨x, hx⟩)
        · simp only [hx, dite_false]
          have hy : ¬∃ j : Fin d, e j = (eC ⟨x, hx⟩).1 := (eC ⟨x, hx⟩).2
          rw [dite_eq_right hy]
          exact congrArg Subtype.val (eC.symm_apply_apply ⟨x, hx⟩)
      right_inv := fun y => by
        by_cases hy : ∃ j : Fin d, e j = y
        · simp only [hy, dite_true]
          have hx : (eAB.symm ⟨y, hy⟩).1.1 < d := (eAB.symm ⟨y, hy⟩).2
          rw [dite_eq_left hx]
          exact congrArg Subtype.val (eAB.apply_symm_apply ⟨y, hy⟩)
        · simp only [hy, dite_false]
          have hx : ¬(eC.symm ⟨y, hy⟩).1.1 < d := (eC.symm ⟨y, hy⟩).2
          rw [dite_eq_right hx]
          exact congrArg Subtype.val (eC.apply_symm_apply ⟨y, hy⟩) }

private theorem extendEmbedding_castLE {d : ℕ} (hd : d ≤ k) (e : Fin d ↪ Fin k) (j : Fin d) :
    extendEmbedding hd e (Fin.castLE hd j) = e j := by
  classical
  have hj : (Fin.castLE hd j).1 < d := j.2
  simp only [extendEmbedding, Equiv.coe_fn_mk, hj, dite_true]
  rfl

/-- Convert an injection `e : Fin d ↪ Fin k` directly to a wire permutation when `d = k`. -/
private noncomputable def permOfDimEq {d : ℕ} (hd : d = k) (e : Fin d ↪ Fin k) :
    Equiv.Perm (Fin k) :=
  Equiv.ofBijective (fun j : Fin k => e (Fin.cast hd.symm j))
    (Finite.injective_iff_bijective.mp fun _ _ hij =>
      Fin.cast_injective hd.symm (e.injective hij))

private theorem place_permOfDimEq {d : ℕ} (hd : d = k) (e : Fin d ↪ Fin k) (U : Gate d) :
    place (permOfDimEq hd e).toEmbedding (hd ▸ U) = place e U := by
  subst hd
  have h : (permOfDimEq rfl e).toEmbedding = e :=
    Function.Embedding.ext fun _ => rfl
  rw [h]

/-- Recorded step data extracted from sweeping a valid suffix `R` of unitary nodes of `C`:
the list of `(π_r, Ũ_r)` pairs (`Ũ_r = U_r ⊗ I_{k - d_r}` on `k` qubits) and final output
permutation `σ_out`. -/
private noncomputable def extractSteps (C : QuantumCircuit k h V E) :
    ∀ (P : List V), C.IsClosedPrefix P → C.WireFrontier P →
      ∀ (R : List V), C.IsValidSuffix P R →
        List (Equiv.Perm (Fin k) × Gate k) × Equiv.Perm (Fin k)
  | P, _, wf, [], hR =>
    ([], C.finalPerm wf fun v hv => (hR.cover v hv).resolve_right (by simp))
  | P, hP, wf, u :: R, hR =>
    let hu : C.kind u = .unitary := (hR.mem_unitary_not_mem u List.mem_cons_self).1
    let huP : u ∉ P := (hR.mem_unitary_not_mem u List.mem_cons_self).2
    let hready := C.ready_of_isValidSuffix_cons hR
    let emb := C.wiresEmb wf u hu huP hready
    let hd : C.dim u ≤ k := C.dim_le_size hu
    let π := extendEmbedding hd emb
    let Uext : Gate k := place (Fin.castLEEmb hd) (C.unitary u hu)
    let rest := extractSteps C (u :: P) (C.isClosedPrefix_cons hP hu huP hready)
      (C.stepFrontier hP wf u hu huP hready) R (C.isValidSuffix_tail hR)
    ((π, Uext) :: rest.1, rest.2)

private theorem extractSteps_length (C : QuantumCircuit k h V E) :
    ∀ (P : List V) (hP : C.IsClosedPrefix P) (wf : C.WireFrontier P)
      (R : List V) (hR : C.IsValidSuffix P R),
      (extractSteps C P hP wf R hR).1.length = R.length
  | _, _, _, [], _ => rfl
  | _, _, _, _ :: R, _ => by
    simp only [extractSteps, List.length_cons]
    exact congrArg Nat.succ (extractSteps_length C _ _ _ R _)

/-- Direct step extraction for a Normal-Form circuit `C`, using `hNF u hu : C.dim u = k` so each
unitary gate already acts on all `k` qubits without tensor padding (`main.tex:514-525`). -/
private noncomputable def extractNFSteps (C : QuantumCircuit k h V E) (hNF : C.IsNormalForm) :
    ∀ (P : List V), C.IsClosedPrefix P → C.WireFrontier P →
      ∀ (R : List V), C.IsValidSuffix P R →
        List (Equiv.Perm (Fin k) × Gate k) × Equiv.Perm (Fin k)
  | P, _, wf, [], hR =>
    ([], C.finalPerm wf fun v hv => (hR.cover v hv).resolve_right (by simp))
  | P, hP, wf, u :: R, hR =>
    let hu : C.kind u = .unitary := (hR.mem_unitary_not_mem u List.mem_cons_self).1
    let huP : u ∉ P := (hR.mem_unitary_not_mem u List.mem_cons_self).2
    let hready := C.ready_of_isValidSuffix_cons hR
    let emb := C.wiresEmb wf u hu huP hready
    let hdim : C.dim u = k := hNF.dim_eq hu
    let π := permOfDimEq hdim emb
    let Uk : Gate k := hdim ▸ C.unitary u hu
    let rest := extractNFSteps C hNF (u :: P) (C.isClosedPrefix_cons hP hu huP hready)
      (C.stepFrontier hP wf u hu huP hready) R (C.isValidSuffix_tail hR)
    ((π, Uk) :: rest.1, rest.2)

private theorem extractNFSteps_length (C : QuantumCircuit k h V E) (hNF : C.IsNormalForm) :
    ∀ (P : List V) (hP : C.IsClosedPrefix P) (wf : C.WireFrontier P)
      (R : List V) (hR : C.IsValidSuffix P R),
      (extractNFSteps C hNF P hP wf R hR).1.length = R.length
  | _, _, _, [], _ => rfl
  | _, _, _, _ :: R, _ => by
    simp only [extractNFSteps, List.length_cons]
    exact congrArg Nat.succ (extractNFSteps_length C hNF _ _ _ R _)

/-- Product of extracted `(π_r, Ũ_r)` steps followed by `wirePermGate σ_out`. -/
private noncomputable def stepsProduct :
    List (Equiv.Perm (Fin k) × Gate k) → Equiv.Perm (Fin k) → Gate k
  | [], σ => wirePermGate σ
  | (π, U) :: rest, σ => stepsProduct rest σ * place π.toEmbedding U

private theorem stepsProduct_extractSteps (C : QuantumCircuit k h V E) :
    ∀ (P : List V) (hP : C.IsClosedPrefix P) (wf : C.WireFrontier P)
      (R : List V) (hR : C.IsValidSuffix P R),
      stepsProduct (extractSteps C P hP wf R hR).1 (extractSteps C P hP wf R hR).2 =
        C.sweepUnitary P hP wf R hR
  | _, _, _, [], _ => by
    rw [C.sweepUnitary_nil]
    rfl
  | P, hP, wf, u :: R, hR => by
    simp only [extractSteps, stepsProduct]
    rw [C.sweepUnitary_cons, stepsProduct_extractSteps C _ _ _ R _, place_trans]
    have hemb :
        (Fin.castLEEmb (C.dim_le_size (hR.mem_unitary_not_mem u List.mem_cons_self).1)).trans
          (extendEmbedding (C.dim_le_size (hR.mem_unitary_not_mem u List.mem_cons_self).1)
            (C.wiresEmb wf u (hR.mem_unitary_not_mem u List.mem_cons_self).1
              (hR.mem_unitary_not_mem u List.mem_cons_self).2
              (C.ready_of_isValidSuffix_cons hR))).toEmbedding =
        C.wiresEmb wf u (hR.mem_unitary_not_mem u List.mem_cons_self).1
          (hR.mem_unitary_not_mem u List.mem_cons_self).2
          (C.ready_of_isValidSuffix_cons hR) := by
      apply Function.Embedding.ext
      intro j
      exact extendEmbedding_castLE
        (C.dim_le_size (hR.mem_unitary_not_mem u List.mem_cons_self).1) _ j
    rw [hemb]

private theorem stepsProduct_extractNFSteps (C : QuantumCircuit k h V E) (hNF : C.IsNormalForm) :
    ∀ (P : List V) (hP : C.IsClosedPrefix P) (wf : C.WireFrontier P)
      (R : List V) (hR : C.IsValidSuffix P R),
      stepsProduct (extractNFSteps C hNF P hP wf R hR).1
          (extractNFSteps C hNF P hP wf R hR).2 =
        C.sweepUnitary P hP wf R hR
  | _, _, _, [], _ => by
    rw [C.sweepUnitary_nil]
    rfl
  | P, hP, wf, u :: R, hR => by
    simp only [extractNFSteps, stepsProduct]
    rw [C.sweepUnitary_cons, stepsProduct_extractNFSteps C hNF _ _ _ R _, place_permOfDimEq]

/-- Build a `LayeredCircuit k h steps.length` from extracted `(π_r, Ũ_r)` steps and `σ_out`,
whose total unitary equals `stepsProduct steps σ_out`. -/
private noncomputable def layeredOfSteps (hle : h ≤ k)
    (steps : List (Equiv.Perm (Fin k) × Gate k)) (σ : Equiv.Perm (Fin k)) :
    LayeredCircuit k h steps.length where
  hle := hle
  gate r := (steps[r.1]).2
  perm l :=
    if hl0 : l.1 = 0 then
      if hn : 0 < steps.length then (steps[0]'hn).1⁻¹ else σ
    else if hlt : l.1 < steps.length then
      (steps[l.1]'hlt).1⁻¹ * (steps[l.1 - 1]'(by omega)).1
    else
      σ * (steps[steps.length - 1]'(by have := l.2; omega)).1

private theorem cumPerm_layeredOfSteps (hle : h ≤ k)
    (steps : List (Equiv.Perm (Fin k) × Gate k)) (σ : Equiv.Perm (Fin k)) :
    (∀ (r : ℕ) (hr : r < steps.length),
        LayeredCircuit.cumPerm (layeredOfSteps hle steps σ).perm (r + 1) (by omega) =
          (steps[r]'hr).1⁻¹) ∧
    LayeredCircuit.cumPerm (layeredOfSteps hle steps σ).perm (steps.length + 1) le_rfl = σ := by
  have h1 : ∀ (r : ℕ) (hr : r < steps.length),
      LayeredCircuit.cumPerm (layeredOfSteps hle steps σ).perm (r + 1) (by omega) =
        (steps[r]'hr).1⁻¹ := by
    intro r
    induction r with
    | zero =>
      intro hr
      rw [LayeredCircuit.cumPerm_succ, LayeredCircuit.cumPerm_zero, mul_one]
      change (layeredOfSteps hle steps σ).perm ⟨0, Nat.zero_lt_succ _⟩ = _
      simp [layeredOfSteps, hr]
    | succ r ih =>
      intro hr
      rw [LayeredCircuit.cumPerm_succ, ih (by omega)]
      change (layeredOfSteps hle steps σ).perm ⟨r + 1, by omega⟩ * (steps[r]'(by omega)).1⁻¹ = _
      simp only [layeredOfSteps, Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false, hr,
        dite_true, Nat.add_sub_cancel, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨h1, ?_⟩
  by_cases h0 : steps.length = 0
  · obtain rfl : steps = [] := List.eq_nil_of_length_eq_zero h0
    simp only [List.length_nil]
    rw [LayeredCircuit.cumPerm_succ, LayeredCircuit.cumPerm_zero, mul_one]
    simp [layeredOfSteps]
  · have hpos : 0 < steps.length := Nat.pos_of_ne_zero h0
    have hprev := h1 (steps.length - 1) (by omega)
    rw [LayeredCircuit.cumPerm_succ]
    have hstep : (layeredOfSteps hle steps σ).perm ⟨steps.length, Nat.lt_succ_self _⟩ =
        σ * (steps[steps.length - 1]'(by omega)).1 := by
      simp only [layeredOfSteps]
      have hne0 : (⟨steps.length, Nat.lt_succ_self _⟩ : Fin (steps.length + 1)).1 ≠ 0 := h0
      have hnotlt : ¬(⟨steps.length, Nat.lt_succ_self _⟩ : Fin (steps.length + 1)).1 <
          steps.length := lt_irrefl _
      rw [dite_eq_right hne0, dite_eq_right hnotlt]
    have hcast : LayeredCircuit.cumPerm (layeredOfSteps hle steps σ).perm steps.length
        (Nat.le_succ _) = (steps[steps.length - 1]'(by omega)).1⁻¹ := by
      have hlen_eq : steps.length = (steps.length - 1) + 1 := by omega
      have heq : ∀ (a b : ℕ) (ha : a ≤ steps.length + 1) (hb : b ≤ steps.length + 1),
          a = b →
          LayeredCircuit.cumPerm (layeredOfSteps hle steps σ).perm a ha =
            LayeredCircuit.cumPerm (layeredOfSteps hle steps σ).perm b hb := by
        rintro a _ ha _ rfl; rfl
      rw [heq steps.length ((steps.length - 1) + 1) (Nat.le_succ _) (by omega) hlen_eq]
      exact hprev
    rw [hstep, hcast, mul_assoc, mul_inv_cancel, mul_one]

private theorem evalUnitary_layeredOfSteps (hle : h ≤ k)
    (steps : List (Equiv.Perm (Fin k) × Gate k)) (σ : Equiv.Perm (Fin k)) :
    (layeredOfSteps hle steps σ).toQuantumCircuit.evalUnitary = stepsProduct steps σ := by
  rw [LayeredCircuit.evalUnitary_toQuantumCircuit]
  have hcum := cumPerm_layeredOfSteps hle steps σ
  have hsuff : ∀ (m r : ℕ) (hr : r ≤ steps.length), steps.length - r = m →
      (layeredOfSteps hle steps σ).layeredSuffixUnitary r hr =
        stepsProduct (steps.drop r) σ := by
    intro m
    induction m with
    | zero =>
      intro r hr hm
      have hrn : r = steps.length := by omega
      subst r
      rw [LayeredCircuit.layeredSuffixUnitary_end, hcum.2, List.drop_length, stepsProduct]
    | succ m ih =>
      intro r hr hm
      have hlt : r < steps.length := by omega
      rw [LayeredCircuit.layeredSuffixUnitary_of_lt _ hlt, ih (r + 1) (by omega) (by omega),
        hcum.1 r hlt, inv_inv]
      have hdrop : steps.drop r = steps[r] :: steps.drop (r + 1) :=
        List.drop_eq_getElem_cons hlt
      rw [hdrop, stepsProduct]
      rfl
  simpa using hsuff steps.length 0 (Nat.zero_le _) (Nat.sub_zero _)

/-- Number of unitary nodes in a quantum circuit `C`. -/
def QuantumCircuit.numUnitary (C : QuantumCircuit k h V E) : ℕ :=
  (Finset.univ.filter fun v : V => C.kind v = .unitary).card

/-- Every topological ordering of the unitary nodes of `C` has length `C.numUnitary`. -/
theorem QuantumCircuit.length_isUnitaryTopoOrder (C : QuantumCircuit k h V E) {L : List V}
    (hL : C.IsUnitaryTopoOrder L) : L.length = C.numUnitary := by
  rw [numUnitary, ← List.toFinset_card_of_nodup hL.nodup]
  congr 1
  ext v
  simp [hL.mem_iff]

/-- A `LayeredCircuit k h n` has exactly `n` unitary nodes. -/
theorem LayeredCircuit.numUnitary_toQuantumCircuit {n : ℕ} (L : LayeredCircuit k h n) :
    L.toQuantumCircuit.numUnitary = n :=
  L.card_unitary_toQuantumCircuit

/-- Constructive Normal-Form transformation (`main.tex:495-510`): replaces each `d`-qubit unitary
gate `U` by `U ⊗ I_{k - d}` along a topological ordering of `C`. -/
noncomputable def toNormalForm (C : QuantumCircuit k h V E) :
    LayeredCircuit k h C.numUnitary := by
  let L := Classical.choose C.exists_isUnitaryTopoOrder
  have hL := Classical.choose_spec C.exists_isUnitaryTopoOrder
  let ex := extractSteps C [] C.isClosedPrefix_nil C.initFrontier L
    (C.isValidSuffix_of_isUnitaryTopoOrder hL)
  have hlen : ex.1.length = C.numUnitary :=
    (extractSteps_length C [] C.isClosedPrefix_nil C.initFrontier L
      (C.isValidSuffix_of_isUnitaryTopoOrder hL)).trans (C.length_isUnitaryTopoOrder hL)
  exact hlen ▸ layeredOfSteps C.hle ex.1 ex.2

/-- The circuit constructed by `toNormalForm` is in Normal Form. -/
theorem isNormalForm_toNormalForm (C : QuantumCircuit k h V E) :
    (toNormalForm C).toQuantumCircuit.IsNormalForm :=
  (toNormalForm C).isNormalForm_toQuantumCircuit

/-- The circuit constructed by `toNormalForm` has the exact same unitary operator as `C`. -/
theorem evalUnitary_toNormalForm (C : QuantumCircuit k h V E) :
    (toNormalForm C).toQuantumCircuit.evalUnitary = C.evalUnitary := by
  unfold toNormalForm
  let L := Classical.choose C.exists_isUnitaryTopoOrder
  have hL := Classical.choose_spec C.exists_isUnitaryTopoOrder
  let ex := extractSteps C [] C.isClosedPrefix_nil C.initFrontier L
    (C.isValidSuffix_of_isUnitaryTopoOrder hL)
  have hlen : ex.1.length = C.numUnitary :=
    (extractSteps_length C [] C.isClosedPrefix_nil C.initFrontier L
      (C.isValidSuffix_of_isUnitaryTopoOrder hL)).trans (C.length_isUnitaryTopoOrder hL)
  have hcast : ∀ {m₁ m₂ : ℕ} (heq : m₁ = m₂) (M : LayeredCircuit k h m₁),
      (heq ▸ M).toQuantumCircuit.evalUnitary = M.toQuantumCircuit.evalUnitary := by
    rintro _ _ rfl _; rfl
  rw [hcast hlen (layeredOfSteps C.hle ex.1 ex.2), evalUnitary_layeredOfSteps,
    stepsProduct_extractSteps, ← C.evalUnitaryAlong_eq_sweepUnitary L hL]
  exact (C.evalUnitary_eq_along hL).symm

/-- **Lemma `NF` (`main.tex:495-498`)**: Every Quantum Circuit is equivalent to a circuit in
Normal Form (with the same number of unitary nodes). -/
theorem lemma_NF (C : QuantumCircuit k h V E) :
    (toNormalForm C).toQuantumCircuit.IsNormalForm ∧
    C.Equiv (toNormalForm C).toQuantumCircuit :=
  ⟨isNormalForm_toNormalForm C,
    QuantumCircuit.equiv_of_evalUnitary_eq (evalUnitary_toNormalForm C).symm⟩

/-! ### Strong Normal Form Transformations (Lemma `SNF` and Section 3.3 Complexity) -/

/-- Alternating generalized-SWAP gate list threading the accumulated wire permutation `acc`
(`main.tex:606-607`): inserts one generalized SWAP gate per gap, length `2 * steps.length + 1`. -/
private noncomputable def genSwapGateListAux (acc : Equiv.Perm (Fin k)) :
    List (Equiv.Perm (Fin k) × Gate k) → Equiv.Perm (Fin k) → List (Gate k)
  | [], σ => [wirePermGate (σ * acc)]
  | (π, U) :: rest, σ =>
    wirePermGate (π⁻¹ * acc) :: U :: genSwapGateListAux π rest σ

private theorem genSwapGateListAux_length (acc : Equiv.Perm (Fin k))
    (steps : List (Equiv.Perm (Fin k) × Gate k)) (σ : Equiv.Perm (Fin k)) :
    (genSwapGateListAux acc steps σ).length = 2 * steps.length + 1 := by
  induction steps generalizing acc with
  | nil => simp [genSwapGateListAux]
  | cons p rest ih =>
    rcases p with ⟨π, U⟩
    simp only [genSwapGateListAux, List.length_cons, ih]
    omega

private theorem gateListProd_genSwapGateListAux (acc : Equiv.Perm (Fin k))
    (steps : List (Equiv.Perm (Fin k) × Gate k)) (σ : Equiv.Perm (Fin k)) :
    gateListProd (genSwapGateListAux acc steps σ) = stepsProduct steps σ * wirePermGate acc := by
  induction steps generalizing acc with
  | nil =>
    simp [genSwapGateListAux, stepsProduct, wirePermGate_mul]
  | cons p rest ih =>
    rcases p with ⟨π, U⟩
    simp only [genSwapGateListAux, gateListProd_cons, stepsProduct]
    rw [ih π, place_perm_eq_conj, wirePermGate_mul]
    simp only [mul_assoc]

/-- Binary-SWAP gate list threading the accumulated wire permutation `acc` (`main.tex:520-525`,
`603-605`): replaces every inter-layer permutation with at most `k * (k - 1) / 2` adjacent
2-qubit SWAP gates. -/
private noncomputable def binSwapGateListAux (acc : Equiv.Perm (Fin k)) :
    List (Equiv.Perm (Fin k) × Gate k) → Equiv.Perm (Fin k) → List (Gate k)
  | [], σ => binarySwapGates k (σ * acc)
  | (π, U) :: rest, σ =>
    binarySwapGates k (π⁻¹ * acc) ++ U :: binSwapGateListAux π rest σ

private theorem binSwapGateListAux_length_le (acc : Equiv.Perm (Fin k))
    (steps : List (Equiv.Perm (Fin k) × Gate k)) (σ : Equiv.Perm (Fin k)) :
    (binSwapGateListAux acc steps σ).length ≤
      steps.length + (steps.length + 1) * (k * (k - 1) / 2) := by
  induction steps generalizing acc with
  | nil =>
    simpa [binSwapGateListAux] using length_binarySwapGates_le k (σ * acc)
  | cons p rest ih =>
    rcases p with ⟨π, U⟩
    simp only [binSwapGateListAux, List.length_append, List.length_cons]
    have h1 := length_binarySwapGates_le k (π⁻¹ * acc)
    have h2 := ih π
    have hring : k * (k - 1) / 2 + (rest.length + (rest.length + 1) * (k * (k - 1) / 2) + 1) =
        rest.length + 1 + (rest.length + 1 + 1) * (k * (k - 1) / 2) := by ring
    omega

private theorem gateListProd_binSwapGateListAux (acc : Equiv.Perm (Fin k))
    (steps : List (Equiv.Perm (Fin k) × Gate k)) (σ : Equiv.Perm (Fin k)) :
    gateListProd (binSwapGateListAux acc steps σ) = stepsProduct steps σ * wirePermGate acc := by
  induction steps generalizing acc with
  | nil =>
    simp [binSwapGateListAux, gateListProd_binarySwapGates, stepsProduct, wirePermGate_mul]
  | cons p rest ih =>
    rcases p with ⟨π, U⟩
    simp only [binSwapGateListAux, gateListProd_append, gateListProd_cons, stepsProduct]
    rw [ih π, gateListProd_binarySwapGates, place_perm_eq_conj, wirePermGate_mul]
    simp only [mul_assoc]

/-- Constructive SNF transformation of a Normal-Form circuit `C` using binary 2-qubit SWAP gates
(`main.tex:514-527`, `603-605`), generating at most `n + (n + 1) * (k * (k - 1) / 2)` gates. -/
noncomputable def toSNFBinarySwapOfNF (C : QuantumCircuit k h V E) (hNF : C.IsNormalForm) :
    SNFCircuit k h :=
  let L := Classical.choose C.exists_isUnitaryTopoOrder
  let hL := Classical.choose_spec C.exists_isUnitaryTopoOrder
  let ex := extractNFSteps C hNF [] C.isClosedPrefix_nil C.initFrontier L
    (C.isValidSuffix_of_isUnitaryTopoOrder hL)
  ⟨binSwapGateListAux 1 ex.1 ex.2, C.hle⟩

/-- Constructive SNF transformation of a Normal-Form circuit `C` using generalized SWAP gates
(`main.tex:606-607`), generating `2 * C.numUnitary + 1` unitary gates (`O(n)`). -/
noncomputable def toSNFGenSwapOfNF (C : QuantumCircuit k h V E) (hNF : C.IsNormalForm) :
    SNFCircuit k h :=
  let L := Classical.choose C.exists_isUnitaryTopoOrder
  let hL := Classical.choose_spec C.exists_isUnitaryTopoOrder
  let ex := extractNFSteps C hNF [] C.isClosedPrefix_nil C.initFrontier L
    (C.isValidSuffix_of_isUnitaryTopoOrder hL)
  ⟨genSwapGateListAux 1 ex.1 ex.2, C.hle⟩

/-- `toSNFBinarySwapOfNF C hNF` preserves the unitary operator of `C`. -/
theorem unitary_toSNFBinarySwapOfNF (C : QuantumCircuit k h V E) (hNF : C.IsNormalForm) :
    (toSNFBinarySwapOfNF C hNF).unitary = C.evalUnitary := by
  rw [SNFCircuit.unitary_eq]
  unfold toSNFBinarySwapOfNF
  dsimp only
  let L := Classical.choose C.exists_isUnitaryTopoOrder
  have hL := Classical.choose_spec C.exists_isUnitaryTopoOrder
  rw [gateListProd_binSwapGateListAux, wirePermGate_one, mul_one, stepsProduct_extractNFSteps,
    ← C.evalUnitaryAlong_eq_sweepUnitary L hL]
  exact (C.evalUnitary_eq_along hL).symm

/-- `toSNFGenSwapOfNF C hNF` preserves the unitary operator of `C`. -/
theorem unitary_toSNFGenSwapOfNF (C : QuantumCircuit k h V E) (hNF : C.IsNormalForm) :
    (toSNFGenSwapOfNF C hNF).unitary = C.evalUnitary := by
  rw [SNFCircuit.unitary_eq]
  unfold toSNFGenSwapOfNF
  dsimp only
  let L := Classical.choose C.exists_isUnitaryTopoOrder
  have hL := Classical.choose_spec C.exists_isUnitaryTopoOrder
  rw [gateListProd_genSwapGateListAux, wirePermGate_one, mul_one, stepsProduct_extractNFSteps,
    ← C.evalUnitaryAlong_eq_sweepUnitary L hL]
  exact (C.evalUnitary_eq_along hL).symm

/-- Gate count of `toSNFGenSwapOfNF C hNF`: exactly `2 * C.numUnitary + 1` (`O(n)`). -/
theorem toSNFGenSwapOfNF_length (C : QuantumCircuit k h V E) (hNF : C.IsNormalForm) :
    (toSNFGenSwapOfNF C hNF).gates.length = 2 * C.numUnitary + 1 := by
  unfold toSNFGenSwapOfNF
  dsimp only
  let L := Classical.choose C.exists_isUnitaryTopoOrder
  have hL := Classical.choose_spec C.exists_isUnitaryTopoOrder
  rw [genSwapGateListAux_length, extractNFSteps_length, C.length_isUnitaryTopoOrder hL]

/-- Gate count of `toSNFBinarySwapOfNF C hNF`: at most `n + (n + 1) * (k * (k - 1) / 2)`. -/
theorem toSNFBinarySwapOfNF_length_le (C : QuantumCircuit k h V E) (hNF : C.IsNormalForm) :
    (toSNFBinarySwapOfNF C hNF).gates.length ≤
      C.numUnitary + (C.numUnitary + 1) * (k * (k - 1) / 2) := by
  unfold toSNFBinarySwapOfNF
  dsimp only
  let L := Classical.choose C.exists_isUnitaryTopoOrder
  have hL := Classical.choose_spec C.exists_isUnitaryTopoOrder
  have hlen : (extractNFSteps C hNF [] C.isClosedPrefix_nil C.initFrontier L
      (C.isValidSuffix_of_isUnitaryTopoOrder hL)).1.length = C.numUnitary :=
    (extractNFSteps_length _ _ _ _ _ _ _).trans (C.length_isUnitaryTopoOrder hL)
  simpa [hlen] using binSwapGateListAux_length_le (k := k) 1
    (extractNFSteps C hNF [] C.isClosedPrefix_nil C.initFrontier L
      (C.isValidSuffix_of_isUnitaryTopoOrder hL)).1
    (extractNFSteps C hNF [] C.isClosedPrefix_nil C.initFrontier L
      (C.isValidSuffix_of_isUnitaryTopoOrder hL)).2

/-- **Lemma `SNF` (`main.tex:514-516`)**: Every Quantum Circuit in Normal Form is equivalent to a
circuit in Strong Normal Form (built via binary 2-qubit SWAP gates). -/
theorem lemma_SNF (C : QuantumCircuit k h V E) (hNF : C.IsNormalForm) :
    (toSNFBinarySwapOfNF C hNF).toQuantumCircuit.IsStrongNormalForm ∧
    C.Equiv (toSNFBinarySwapOfNF C hNF).toQuantumCircuit := by
  refine ⟨(toSNFBinarySwapOfNF C hNF).isStrongNormalForm_toQuantumCircuit, ?_⟩
  apply QuantumCircuit.equiv_of_evalUnitary_eq
  rw [SNFCircuit.evalUnitary_toQuantumCircuit, unitary_toSNFBinarySwapOfNF]

/-- Generalized-SWAP variant of Lemma `SNF` (`main.tex:606-607`), yielding `2n + 1` unitary gates.
-/
theorem lemma_SNF_genSwap (C : QuantumCircuit k h V E) (hNF : C.IsNormalForm) :
    (toSNFGenSwapOfNF C hNF).toQuantumCircuit.IsStrongNormalForm ∧
    C.Equiv (toSNFGenSwapOfNF C hNF).toQuantumCircuit := by
  refine ⟨(toSNFGenSwapOfNF C hNF).isStrongNormalForm_toQuantumCircuit, ?_⟩
  apply QuantumCircuit.equiv_of_evalUnitary_eq
  rw [SNFCircuit.evalUnitary_toQuantumCircuit, unitary_toSNFGenSwapOfNF]

/-- Two-stage `C → NF → SNF` normalization using binary 2-qubit SWAP gates (`main.tex:590-605`). -/
noncomputable def toSNFBinarySwap (C : QuantumCircuit k h V E) : SNFCircuit k h :=
  toSNFBinarySwapOfNF (toNormalForm C).toQuantumCircuit (isNormalForm_toNormalForm C)

/-- Two-stage `C → NF → SNF` normalization using generalized SWAP gates (`main.tex:606-607`). -/
noncomputable def toSNFGenSwap (C : QuantumCircuit k h V E) : SNFCircuit k h :=
  toSNFGenSwapOfNF (toNormalForm C).toQuantumCircuit (isNormalForm_toNormalForm C)

/-- `toSNFBinarySwap C` preserves the circuit unitary exactly. -/
theorem unitary_toSNFBinarySwap (C : QuantumCircuit k h V E) :
    (toSNFBinarySwap C).unitary = C.evalUnitary := by
  rw [toSNFBinarySwap, unitary_toSNFBinarySwapOfNF, evalUnitary_toNormalForm]

/-- `toSNFGenSwap C` preserves the circuit unitary exactly. -/
theorem unitary_toSNFGenSwap (C : QuantumCircuit k h V E) :
    (toSNFGenSwap C).unitary = C.evalUnitary := by
  rw [toSNFGenSwap, unitary_toSNFGenSwapOfNF, evalUnitary_toNormalForm]

/-- Gate count of `toSNFGenSwap C`: exactly `2 * C.numUnitary + 1` (`O(n)`, `main.tex:606-607`). -/
theorem toSNFGenSwap_length (C : QuantumCircuit k h V E) :
    (toSNFGenSwap C).gates.length = 2 * C.numUnitary + 1 := by
  rw [toSNFGenSwap, toSNFGenSwapOfNF_length, LayeredCircuit.numUnitary_toQuantumCircuit]

/-- Gate count of `toSNFBinarySwap C`: at most `n + (n + 1) * (k * (k - 1) / 2)`
(`O(n * k^2)`, `main.tex:603-605`). -/
theorem toSNFBinarySwap_length_le (C : QuantumCircuit k h V E) :
    (toSNFBinarySwap C).gates.length ≤
      C.numUnitary + (C.numUnitary + 1) * (k * (k - 1) / 2) := by
  rw [toSNFBinarySwap]
  simpa [LayeredCircuit.numUnitary_toQuantumCircuit] using
    toSNFBinarySwapOfNF_length_le (toNormalForm C).toQuantumCircuit (isNormalForm_toNormalForm C)

end LemmaNFAndSNF

end Papers.arxiv_1708_06312
