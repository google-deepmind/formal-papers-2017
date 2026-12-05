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

public import CslibFrontier.Computability.Circuit.Quantum.Basic

import CslibFrontier.Computability.Circuit.Quantum.Parallel

/-!
# Wire Permutations, Placed-Gate Algebra, and Binary SWAP Decompositions

Foundational unitary-gate algebra on `Cslib.Quantum.Qubits k` supporting Sections 3.1 and 3.3
(`main.tex:480-527`, `602-608`) of Anticoli, Piazza, Taglialegne, and Zuliani,
*Verifying Quantum Programs: From Quipper to QPMC* (`arXiv:1708.06312`).

## Main definitions

* `Papers.arxiv_1708_06312.wirePermGate`: generalized `k`-qubit SWAP unitary realizing a wire
  permutation `π ∈ S_k` (`main.tex:521-525`).
* `Papers.arxiv_1708_06312.swap2Gate`: the binary 2-qubit SWAP gate `|x, y⟩ ↦ |y, x⟩`
  (`main.tex:520`).
* `Papers.arxiv_1708_06312.adjSwapPerm`, `adjSwapGate`: adjacent 2-qubit SWAP permutation and
  its `k`-qubit placed gate.
* `Papers.arxiv_1708_06312.adjacentSwapFactors`: explicit decomposition of any permutation
  `π : Equiv.Perm (Fin k)` into at most `k * (k - 1) / 2` adjacent transpositions.
* `Papers.arxiv_1708_06312.prefixBits`: projection onto the first `h ≤ k` qubits.

## Main results

* `Papers.arxiv_1708_06312.wirePermGate_mul`, `place_trans`, `place_perm_eq_conj`,
  `place_comm_of_disjoint`: placed-gate functoriality, conjugation, and disjoint commutation.
* `Papers.arxiv_1708_06312.adjacentSwapFactors_prod`, `adjacentSwapFactors_length_le`:
  every generalized SWAP gate factors into at most `k * (k - 1) / 2` binary 2-qubit SWAP gates
  (`main.tex:520-521`, `603-605`).
-/

public section

namespace Papers.arxiv_1708_06312

open Matrix Finset Cslib.Quantum

section WirePermAndPlace

variable {k m d : ℕ}

/-- The generalized SWAP unitary gate on `k` qubits realizing a wire permutation `π : Perm (Fin k)`
by moving wire `j` to wire `π j`, i.e., `|x⟩ ↦ |x ∘ π⁻¹⟩` (`main.tex:520-525`). -/
noncomputable def wirePermGate (π : Equiv.Perm (Fin k)) : Gate k :=
  Gate.ofPerm (Equiv.arrowCongr π (Equiv.refl Bool))

/-- Matrix entries of `wirePermGate π`. -/
theorem wirePermGate_apply (π : Equiv.Perm (Fin k)) (y x : Fin k → Bool) :
    ((wirePermGate π : Gate k) : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x =
      if y = x ∘ π.symm then 1 else 0 := by
  have h := Gate.ofPerm_apply (Equiv.arrowCongr π (Equiv.refl Bool)) y x
  have hcomp : (Equiv.arrowCongr π (Equiv.refl Bool)) x = x ∘ π.symm := rfl
  rw [hcomp] at h
  exact h

/-- `wirePermGate 1 = 1`. -/
@[simp]
theorem wirePermGate_one : wirePermGate (1 : Equiv.Perm (Fin k)) = 1 := by
  apply Subtype.ext
  ext y x
  rw [wirePermGate_apply, OneMemClass.coe_one, Matrix.one_apply]
  have h1 : x ∘ (1 : Equiv.Perm (Fin k)).symm = x := rfl
  rw [h1]

/-- `wirePermGate` is multiplicative: `wirePermGate (π₁ * π₂) = wirePermGate π₁ * wirePermGate π₂`.
-/
theorem wirePermGate_mul (π₁ π₂ : Equiv.Perm (Fin k)) :
    wirePermGate (π₁ * π₂) = wirePermGate π₁ * wirePermGate π₂ := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, wirePermGate_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (x ∘ π₂.symm)]
  · have heq : (y = x ∘ (π₁ * π₂).symm) ↔ (y = (x ∘ π₂.symm) ∘ π₁.symm) := Iff.rfl
    simp [heq]
  · intro z _ hz
    simp [hz]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- `wirePermGate` commutes with inversion. -/
theorem wirePermGate_inv (π : Equiv.Perm (Fin k)) :
    wirePermGate π⁻¹ = (wirePermGate π)⁻¹ := by
  apply mul_right_cancel (b := wirePermGate π)
  rw [← wirePermGate_mul, inv_mul_cancel, wirePermGate_one, inv_mul_cancel]

/-- Action of `wirePermGate π` on a computational basis state `|x⟩`. -/
theorem unitaryEquiv_wirePermGate_ket (π : Equiv.Perm (Fin k)) (x : Fin k → Bool) :
    unitaryEquiv (wirePermGate π) (ket x) = ket (x ∘ π.symm) := by
  ext y
  simp [unitaryEquiv_apply, Matrix.mulVec, dotProduct, wirePermGate_apply, ket_apply]

/-- `place` along the identity embedding is the identity on `Gate k`. -/
@[simp]
theorem place_refl (U : Gate k) : place (Function.Embedding.refl (Fin k)) U = U := by
  apply Subtype.ext
  ext y x
  rw [place_apply]
  have hall : ∀ j : Fin k, (¬∃ i : Fin k, (Function.Embedding.refl (Fin k)) i = j) → y j = x j :=
    fun j hj => absurd ⟨j, rfl⟩ hj
  rw [ite_eq_left hall]
  rfl

/-- Functoriality of `place` under composition of wire embeddings. -/
theorem place_trans (e₁ : Fin d ↪ Fin m) (e₂ : Fin m ↪ Fin k) (U : Gate d) :
    place e₂ (place e₁ U) = place (e₁.trans e₂) U := by
  apply Subtype.ext
  ext y x
  have hg := PlacedGate.matrix_mapWires e₂ ⟨d, U, e₁⟩ y x
  have hlhs : (place e₂ (place e₁ U) : Matrix _ _ ℂ) y x =
      if AgreeOff e₂ y x then (PlacedGate.mk d U e₁).matrix.1 (y ∘ e₂) (x ∘ e₂) else 0 := by
    rw [place_apply]
    have hiff : (∀ j, (¬∃ i, e₂ i = j) → y j = x j) ↔ AgreeOff e₂ y x := by
      simp [AgreeOff]
    rw [if_congr hiff rfl rfl]
    rfl
  exact hlhs.trans hg.symm

/-- Placing a `k`-qubit gate along a permutation `π` equals conjugation by `wirePermGate π`. -/
theorem place_perm_eq_conj (π : Equiv.Perm (Fin k)) (U : Gate k) :
    place π.toEmbedding U = wirePermGate π * U * wirePermGate π⁻¹ := by
  apply Subtype.ext
  ext y x
  rw [place_apply]
  have hsurj : ∀ j : Fin k, (¬∃ i : Fin k, π.toEmbedding i = j) → y j = x j :=
    fun j hj => absurd ⟨π.symm j, π.apply_symm_apply j⟩ hj
  rw [ite_eq_left hsurj]
  simp only [Submonoid.coe_mul, Matrix.mul_apply, wirePermGate_apply, Equiv.Perm.inv_def,
    Equiv.symm_symm]
  rw [Finset.sum_eq_single (x ∘ π)]
  · rw [ite_eq_left rfl, mul_one]
    rw [Finset.sum_eq_single (y ∘ π)]
    · have hy : y = (y ∘ π) ∘ π.symm := by
        funext i
        simp
      rw [ite_eq_left hy, one_mul]
      rfl
    · intro z _ hz
      have hne : y ≠ z ∘ π.symm := by
        intro hEq
        apply hz
        funext i
        have hi := congrFun hEq (π i)
        simpa using hi.symm
      rw [ite_eq_right hne, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · intro z _ hz
    rw [ite_eq_right hz, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Placing a gate after a wire permutation `π` conjugates the placed gate by `wirePermGate π`. -/
theorem place_comp_perm (π : Equiv.Perm (Fin k)) (e : Fin d ↪ Fin k) (U : Gate d) :
    place (e.trans π.toEmbedding) U = wirePermGate π * place e U * wirePermGate π⁻¹ := by
  rw [← place_trans, place_perm_eq_conj]

/-- Gates placed on disjoint sets of wires commute. -/
theorem place_comm_of_disjoint {d₁ d₂ : ℕ} {e₁ : Fin d₁ ↪ Fin k} {e₂ : Fin d₂ ↪ Fin k}
    (hdisj : ∀ i j, e₁ i ≠ e₂ j) (U₁ : Gate d₁) (U₂ : Gate d₂) :
    place e₁ U₁ * place e₂ U₂ = place e₂ U₂ * place e₁ U₁ := by
  apply Subtype.ext
  ext y x
  have eval_prod :
      ∀ {a b : ℕ} (ea : Fin a ↪ Fin k) (eb : Fin b ↪ Fin k)
        (_hab : ∀ i j, ea i ≠ eb j) (Ua : Gate a) (Ub : Gate b),
        ((place ea Ua * place eb Ub : Gate k) : Matrix _ _ ℂ) y x =
          if ∀ j, (∀ i, ea i ≠ j) → (∀ r, eb r ≠ j) → y j = x j then
            (Ua : Matrix _ _ ℂ) (y ∘ ea) (x ∘ ea) * (Ub : Matrix _ _ ℂ) (y ∘ eb) (x ∘ eb)
          else 0 := by
    intro a b ea eb hab Ua Ub
    simp only [Submonoid.coe_mul, Matrix.mul_apply, place_apply]
    split_ifs with hxy
    · let z₀ : Fin k → Bool := glue eb (y ∘ eb) x
      rw [Finset.sum_eq_single z₀]
      · have hz1 : ∀ j, (¬∃ i, ea i = j) → y j = z₀ j := by
          intro j hj
          push Not at hj
          by_cases hjb : ∃ r, eb r = j
          · obtain ⟨r, rfl⟩ := hjb
            simp [z₀]
          · push Not at hjb
            change y j = glue eb (y ∘ eb) x j
            rw [glue_of_not eb _ x hjb]
            exact hxy j hj hjb
        have hz2 : ∀ j, (¬∃ r, eb r = j) → z₀ j = x j := by
          intro j hj
          push Not at hj
          exact glue_of_not eb _ x hj
        have hcomp1 : z₀ ∘ ea = x ∘ ea := by
          funext i
          exact glue_of_not eb _ x fun r => (hab i r).symm
        have hcomp2 : z₀ ∘ eb = y ∘ eb := glue_comp eb (y ∘ eb) x
        rw [ite_eq_left hz1, ite_eq_left hz2, hcomp1, hcomp2]
      · intro z _ hz
        by_cases h1 : ∀ j, (¬∃ i, ea i = j) → y j = z j
        · by_cases h2 : ∀ j, (¬∃ r, eb r = j) → z j = x j
          · exfalso
            apply hz
            funext j
            by_cases hjb : ∃ r, eb r = j
            · obtain ⟨r, rfl⟩ := hjb
              have hnot_a : ¬∃ i, ea i = eb r := by
                rintro ⟨i, hi⟩
                exact hab i r hi
              simp [z₀, (h1 (eb r) hnot_a).symm]
            · change z j = glue eb (y ∘ eb) x j
              rw [glue_of_not eb _ x (forall_not_of_not_exists hjb)]
              exact h2 j hjb
          · rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ j, (¬∃ i, ea i = j) → y j = z j
      · by_cases h2 : ∀ j, (¬∃ r, eb r = j) → z j = x j
        · exfalso
          apply hxy
          intro j hja hjb
          exact (h1 j (by push Not; exact hja)).trans (h2 j (by push Not; exact hjb))
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  rw [eval_prod e₁ e₂ hdisj U₁ U₂, eval_prod e₂ e₁ (fun i j => (hdisj j i).symm) U₂ U₁]
  have hiff : (∀ j, (∀ i, e₁ i ≠ j) → (∀ r, e₂ r ≠ j) → y j = x j) ↔
      (∀ j, (∀ r, e₂ r ≠ j) → (∀ i, e₁ i ≠ j) → y j = x j) :=
    ⟨fun h j h2 h1 => h j h1 h2, fun h j h1 h2 => h j h2 h1⟩
  rw [if_congr hiff (mul_comm _ _) rfl]

/-- Projection of a `k`-bit computational basis string onto its first `h ≤ k` measured qubits. -/
def prefixBits (k h : ℕ) (hle : h ≤ k) (x : Fin k → Bool) : Fin h → Bool :=
  fun j => x (Fin.castLE hle j)

@[simp]
theorem prefixBits_apply (k h : ℕ) (hle : h ≤ k) (x : Fin k → Bool) (j : Fin h) :
    prefixBits k h hle x j = x (Fin.castLE hle j) := by
  rfl

end WirePermAndPlace

section BinarySwapDecomposition

/-- The 2-qubit binary SWAP gate `SWAP |x, y⟩ = |y, x⟩` (`main.tex:520`). -/
noncomputable def swap2Gate : Gate 2 :=
  wirePermGate (Equiv.swap (0 : Fin 2) 1)

/-- `swap2Gate` swaps the two bits of a computational basis state `|x, y⟩ ↦ |y, x⟩`. -/
theorem unitaryEquiv_swap2Gate_ket (x : Fin 2 → Bool) :
    unitaryEquiv swap2Gate (ket x) = ket (fun i => x (Equiv.swap (0 : Fin 2) 1 i)) := by
  exact unitaryEquiv_wirePermGate_ket (Equiv.swap (0 : Fin 2) 1) x

/-- Wire embedding picking the adjacent pair `(i, i + 1)` inside a `k`-qubit register. -/
def adjPairEmb (k : ℕ) (i : Fin (k - 1)) : Fin 2 ↪ Fin k where
  toFun a := if a = 0 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
  inj' a b h := by
    fin_cases a <;> fin_cases b <;> simp at h ⊢

@[simp]
private theorem adjPairEmb_zero (k : ℕ) (i : Fin (k - 1)) :
    adjPairEmb k i 0 = ⟨i.1, by omega⟩ := by
  rfl

@[simp]
private theorem adjPairEmb_one (k : ℕ) (i : Fin (k - 1)) :
    adjPairEmb k i 1 = ⟨i.1 + 1, by omega⟩ := by
  rfl

/-- Adjacent transposition swapping wires `i` and `i + 1` in `Fin k`. -/
def adjSwapPerm (k : ℕ) (i : Fin (k - 1)) : Equiv.Perm (Fin k) :=
  Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩

/-- The `k`-qubit binary SWAP gate swapping adjacent wires `i` and `i + 1`. -/
noncomputable def adjSwapGate (k : ℕ) (i : Fin (k - 1)) : Gate k :=
  place (adjPairEmb k i) swap2Gate

/-- Placing `swap2Gate` on wires `(i, i + 1)` equals `wirePermGate (adjSwapPerm k i)`. -/
theorem adjSwapGate_eq_wirePermGate (k : ℕ) (i : Fin (k - 1)) :
    adjSwapGate k i = wirePermGate (adjSwapPerm k i) := by
  apply Subtype.ext
  ext y x
  rw [adjSwapGate, place_apply, wirePermGate_apply]
  let a : Fin k := ⟨i.1, by omega⟩
  let b : Fin k := ⟨i.1 + 1, by omega⟩
  have hswap_self : (adjSwapPerm k i).symm = adjSwapPerm k i := Equiv.symm_swap a b
  have hiff : y = x ∘ (adjSwapPerm k i).symm ↔
      (∀ j, (¬∃ r : Fin 2, adjPairEmb k i r = j) → y j = x j) ∧
      y ∘ adjPairEmb k i = (x ∘ adjPairEmb k i) ∘ (Equiv.swap (0 : Fin 2) 1).symm := by
    rw [hswap_self]
    constructor
    · intro hy
      refine ⟨fun j hj => ?_, ?_⟩
      · have hja : j ≠ a := fun h => hj ⟨0, by simp [a, h]⟩
        have hjb : j ≠ b := fun h => hj ⟨1, by simp [b, h]⟩
        rw [hy]
        simp [adjSwapPerm, a, b, Equiv.swap_apply_of_ne_of_ne hja hjb]
      · funext r
        fin_cases r
        · rw [hy]
          simp [adjSwapPerm]
        · rw [hy]
          simp [adjSwapPerm]
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hja : j = a
      · subst hja
        have h0 := congrFun hon 0
        simpa [adjSwapPerm, a] using h0
      · by_cases hjb : j = b
        · subst hjb
          have h1 := congrFun hon 1
          simpa [adjSwapPerm, b] using h1
        · have hnot : ¬∃ r : Fin 2, adjPairEmb k i r = j := by
            rintro ⟨r, hr⟩
            fin_cases r
            · exact hja (by simpa [a] using hr.symm)
            · exact hjb (by simpa [b] using hr.symm)
          rw [hoff j hnot]
          simp [adjSwapPerm, a, b, Equiv.swap_apply_of_ne_of_ne hja hjb]
  rw [swap2Gate, wirePermGate_apply, ← ite_and]
  exact if_congr hiff.symm rfl rfl

/-- Adjacent swaps moving position `p` upward to `Fin.last n` in `Fin (n + 1)`. -/
private def bubbleToLastAux (n : ℕ) : ℕ → List (Fin n)
  | 0 => []
  | d + 1 =>
    if h : n - (d + 1) < n then
      bubbleToLastAux n d ++ [⟨n - (d + 1), h⟩]
    else []

private theorem bubbleToLastAux_length (n d : ℕ) (hd : d ≤ n) :
    (bubbleToLastAux n d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hlt : n - (d + 1) < n := by omega
    simp [bubbleToLastAux, hlt, ih (by omega)]

private theorem bubbleToLastAux_apply (n d : ℕ) (hd : d ≤ n) :
    ((bubbleToLastAux n d).map (adjSwapPerm (n + 1))).prod ⟨n - d, by omega⟩ = Fin.last n := by
  induction d with
  | zero =>
    simp [bubbleToLastAux, Fin.last]
  | succ d ih =>
    have hlt : n - (d + 1) < n := by omega
    simp only [bubbleToLastAux, hlt, dite_true, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton, Equiv.Perm.coe_mul, Function.comp_apply]
    have hstep : adjSwapPerm (n + 1) ⟨n - (d + 1), by omega⟩ ⟨n - (d + 1), by omega⟩ =
        ⟨n - d, by omega⟩ := by
      have h1 : (⟨n - (d + 1) + 1, by omega⟩ : Fin (n + 1)) = ⟨n - d, by omega⟩ := by
        apply Fin.ext
        dsimp only
        omega
      simp [adjSwapPerm, h1]
    rw [hstep]
    exact ih (by omega)

/-- Extend a permutation of `Fin n` to `Fin (n + 1)` fixing `Fin.last n`. -/
private def extendPermSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i => (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i => (σ.symm i).castSucc)
  left_inv x := by
    cases x using Fin.lastCases with
    | last => simp
    | cast i => simp
  right_inv x := by
    cases x using Fin.lastCases with
    | last => simp
    | cast i => simp

private theorem extendPermSucc_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPermSucc σ i.castSucc = (σ i).castSucc := by
  simp [extendPermSucc]

private theorem extendPermSucc_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    extendPermSucc σ (Fin.last n) = Fin.last n := by
  simp [extendPermSucc]

private theorem extendPermSucc_adjSwap {n : ℕ} (j : Fin (n - 1)) :
    extendPermSucc (adjSwapPerm n j) = adjSwapPerm (n + 1) ⟨j.1, by omega⟩ := by
  ext x
  cases x using Fin.lastCases with
  | last =>
    rw [extendPermSucc_last]
    have h1 : Fin.last n ≠ ⟨j.1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
    have h2 : Fin.last n ≠ ⟨j.1 + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
    simp [adjSwapPerm, Equiv.swap_apply_of_ne_of_ne h1 h2]
  | cast i =>
    rw [extendPermSucc_castSucc]
    by_cases h1 : i = ⟨j.1, by omega⟩
    · subst h1
      simp [adjSwapPerm]
    · by_cases h2 : i = ⟨j.1 + 1, by omega⟩
      · subst h2
        simp [adjSwapPerm]
      · have h1' : i.castSucc ≠ ⟨j.1, by omega⟩ := fun h =>
          h1 (Fin.ext (by simpa using congrArg Fin.val h))
        have h2' : i.castSucc ≠ ⟨j.1 + 1, by omega⟩ := fun h =>
          h2 (Fin.ext (by simpa using congrArg Fin.val h))
        simp [adjSwapPerm, Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne h1' h2']

private theorem extendPermSucc_mul {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    extendPermSucc (σ₁ * σ₂) = extendPermSucc σ₁ * extendPermSucc σ₂ := by
  ext x
  cases x using Fin.lastCases with
  | last => simp [extendPermSucc_last]
  | cast i => simp [extendPermSucc_castSucc]

private theorem extendPermSucc_one {n : ℕ} :
    extendPermSucc (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x
  cases x using Fin.lastCases with
  | last => simp [extendPermSucc_last]
  | cast i => simp [extendPermSucc_castSucc]

private theorem extendPermSucc_list_prod {n : ℕ} (l : List (Equiv.Perm (Fin n))) :
    extendPermSucc l.prod = (l.map extendPermSucc).prod := by
  induction l with
  | nil => simp [extendPermSucc_one]
  | cons g l ih => simp [extendPermSucc_mul, ih]

/-- Restrict a permutation of `Fin (n + 1)` that fixes `Fin.last n` to `Equiv.Perm (Fin n)`. -/
private def restrictPermLast {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (hlast : π (Fin.last n) = Fin.last n) : Equiv.Perm (Fin n) where
  toFun i := ⟨(π i.castSucc).1, by
    have hne : π i.castSucc ≠ Fin.last n := by
      intro h
      have hi : i.castSucc = Fin.last n := π.injective (h.trans hlast.symm)
      have := congrArg Fin.val hi
      simp [Fin.last] at this
      omega
    have := (π i.castSucc).2
    have hval : (π i.castSucc).1 ≠ n := fun hv => hne (Fin.ext hv)
    omega⟩
  invFun i := ⟨(π.symm i.castSucc).1, by
    have hlast' : π.symm (Fin.last n) = Fin.last n := (Equiv.symm_apply_eq π).mpr hlast.symm
    have hne : π.symm i.castSucc ≠ Fin.last n := by
      intro h
      have hi : i.castSucc = Fin.last n := π.symm.injective (h.trans hlast'.symm)
      have := congrArg Fin.val hi
      simp [Fin.last] at this
      omega
    have := (π.symm i.castSucc).2
    have hval : (π.symm i.castSucc).1 ≠ n := fun hv => hne (Fin.ext hv)
    omega⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    have hcast :
        Fin.castSucc (⟨(π i.castSucc).1, by
          have hne : π i.castSucc ≠ Fin.last n := by
            intro h
            have hi : i.castSucc = Fin.last n := π.injective (h.trans hlast.symm)
            have := congrArg Fin.val hi
            simp [Fin.last] at this
            omega
          have := (π i.castSucc).2
          have hval : (π i.castSucc).1 ≠ n := fun hv => hne (Fin.ext hv)
          omega⟩ : Fin n) = π i.castSucc := Fin.ext rfl
    rw [hcast, Equiv.symm_apply_apply]
    rfl
  right_inv i := by
    apply Fin.ext
    dsimp only
    have hcast :
        Fin.castSucc (⟨(π.symm i.castSucc).1, by
          have hlast' : π.symm (Fin.last n) = Fin.last n :=
            (Equiv.symm_apply_eq π).mpr hlast.symm
          have hne : π.symm i.castSucc ≠ Fin.last n := by
            intro h
            have hi : i.castSucc = Fin.last n := π.symm.injective (h.trans hlast'.symm)
            have := congrArg Fin.val hi
            simp [Fin.last] at this
            omega
          have := (π.symm i.castSucc).2
          have hval : (π.symm i.castSucc).1 ≠ n := fun hv => hne (Fin.ext hv)
          omega⟩ : Fin n) = π.symm i.castSucc := Fin.ext rfl
    rw [hcast, Equiv.apply_symm_apply]
    rfl

private theorem extendPermSucc_restrictPermLast {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (hlast : π (Fin.last n) = Fin.last n) :
    extendPermSucc (restrictPermLast π hlast) = π := by
  ext x
  cases x using Fin.lastCases with
  | last => rw [extendPermSucc_last, hlast]
  | cast i =>
    rw [extendPermSucc_castSucc]
    rfl

/-- Decompose any permutation `π : Equiv.Perm (Fin k)` into a list of adjacent transpositions
`Fin (k - 1)` of length at most `k * (k - 1) / 2` (`main.tex:520-521`, `603-605`). -/
def adjacentSwapFactors : ∀ (k : ℕ), Equiv.Perm (Fin k) → List (Fin (k - 1))
  | 0, _ => []
  | n + 1, π =>
    let p : Fin (n + 1) := π⁻¹ (Fin.last n)
    let tail : List (Fin n) := bubbleToLastAux n (n - p.1)
    let τ : Equiv.Perm (Fin (n + 1)) := (tail.map (adjSwapPerm (n + 1))).prod
    have hτp : τ p = Fin.last n := by
      have hp : (⟨n - (n - p.1), by omega⟩ : Fin (n + 1)) = p := by
        apply Fin.ext
        dsimp only
        have := p.2
        omega
      simpa [τ, tail, hp] using bubbleToLastAux_apply n (n - p.1) (Nat.sub_le n p.1)
    have hlast : (π * τ⁻¹) (Fin.last n) = Fin.last n := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      have hinv : τ⁻¹ (Fin.last n) = p := (Equiv.symm_apply_eq τ).mpr hτp.symm
      rw [hinv]
      simp [p]
    let sub := adjacentSwapFactors n (restrictPermLast (π * τ⁻¹) hlast)
    (sub.map fun j : Fin (n - 1) => (⟨j.1, by omega⟩ : Fin n)) ++ tail

/-- The product of `adjacentSwapFactors k π` equals `π`. -/
theorem adjacentSwapFactors_prod :
    ∀ (k : ℕ) (π : Equiv.Perm (Fin k)),
      ((adjacentSwapFactors k π).map (adjSwapPerm k)).prod = π
  | 0, π => by
    ext x
    exact x.elim0
  | n + 1, π => by
    simp only [adjacentSwapFactors, List.map_append, List.prod_append, List.map_map]
    set p : Fin (n + 1) := π⁻¹ (Fin.last n)
    set tail : List (Fin n) := bubbleToLastAux n (n - p.1)
    set τ : Equiv.Perm (Fin (n + 1)) := (tail.map (adjSwapPerm (n + 1))).prod
    have hτp : τ p = Fin.last n := by
      have hp : (⟨n - (n - p.1), by omega⟩ : Fin (n + 1)) = p := by
        apply Fin.ext
        dsimp only
        have := p.2
        omega
      simpa [τ, tail, hp] using bubbleToLastAux_apply n (n - p.1) (Nat.sub_le n p.1)
    have hlast : (π * τ⁻¹) (Fin.last n) = Fin.last n := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      have hinv : τ⁻¹ (Fin.last n) = p := (Equiv.symm_apply_eq τ).mpr hτp.symm
      rw [hinv]
      simp [p]
    have hsub_eq :
        ((adjacentSwapFactors n (restrictPermLast (π * τ⁻¹) hlast)).map
          (adjSwapPerm (n + 1) ∘ fun j : Fin (n - 1) => (⟨j.1, by omega⟩ : Fin n))).prod =
          π * τ⁻¹ := by
      have hcomp :
          (adjSwapPerm (n + 1) ∘ fun j : Fin (n - 1) => (⟨j.1, by omega⟩ : Fin n)) =
            extendPermSucc ∘ adjSwapPerm n := by
        funext j
        exact (extendPermSucc_adjSwap j).symm
      rw [hcomp, ← List.map_map, ← extendPermSucc_list_prod, adjacentSwapFactors_prod,
        extendPermSucc_restrictPermLast]
    rw [hsub_eq, mul_assoc, inv_mul_cancel, mul_one]

/-- Every permutation of `Fin k` factors into at most `k * (k - 1) / 2` adjacent swaps
(`main.tex:603-605`). -/
theorem adjacentSwapFactors_length_le :
    ∀ (k : ℕ) (π : Equiv.Perm (Fin k)),
      (adjacentSwapFactors k π).length ≤ k * (k - 1) / 2
  | 0, _ => by simp [adjacentSwapFactors]
  | n + 1, π => by
    simp only [adjacentSwapFactors, List.length_append, List.length_map]
    set p : Fin (n + 1) := π⁻¹ (Fin.last n)
    have htail : (bubbleToLastAux n (n - p.1)).length = n - p.1 :=
      bubbleToLastAux_length n (n - p.1) (Nat.sub_le n p.1)
    have hle : n - p.1 ≤ n := Nat.sub_le n p.1
    have harith : n * (n - 1) / 2 + n = (n + 1) * n / 2 := by
      cases n with
      | zero => simp
      | succ m =>
        have h1 : (m + 1) * (m + 1 - 1) + 2 * (m + 1) = (m + 1 + 1) * (m + 1) := by
          simp only [Nat.add_sub_cancel]
          ring
        omega
    have hsub := adjacentSwapFactors_length_le n (restrictPermLast
      (π * ((bubbleToLastAux n (n - p.1)).map (adjSwapPerm (n + 1))).prod⁻¹) (by
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        have hτp : ((bubbleToLastAux n (n - p.1)).map (adjSwapPerm (n + 1))).prod p =
            Fin.last n := by
          have hp : (⟨n - (n - p.1), by omega⟩ : Fin (n + 1)) = p := by
            apply Fin.ext
            dsimp only
            have := p.2
            omega
          simpa [hp] using bubbleToLastAux_apply n (n - p.1) (Nat.sub_le n p.1)
        have hinv : ((bubbleToLastAux n (n - p.1)).map (adjSwapPerm (n + 1))).prod⁻¹
            (Fin.last n) = p :=
          (Equiv.symm_apply_eq _).mpr hτp.symm
        rw [hinv]
        simp [p]))
    rw [htail]
    exact le_trans (Nat.add_le_add hsub hle) (le_of_eq harith)

/-- Gate-list product of a sequence of `k`-qubit gates applied first-to-last (`U_m ⋯ U_1`). -/
noncomputable def gateListProd {k : ℕ} : List (Gate k) → Gate k
  | [] => 1
  | U :: rest => gateListProd rest * U

@[simp]
theorem gateListProd_nil {k : ℕ} : gateListProd ([] : List (Gate k)) = 1 := by
  rfl

@[simp]
theorem gateListProd_cons {k : ℕ} (U : Gate k) (rest : List (Gate k)) :
    gateListProd (U :: rest) = gateListProd rest * U := by
  rfl

@[simp]
theorem gateListProd_append {k : ℕ} (L₁ L₂ : List (Gate k)) :
    gateListProd (L₁ ++ L₂) = gateListProd L₂ * gateListProd L₁ := by
  induction L₁ with
  | nil => simp
  | cons U rest ih => simp [ih, mul_assoc]

/-- The reversed list of adjacent 2-qubit SWAP gates implementing `wirePermGate π`
(`main.tex:520-521`). -/
noncomputable def binarySwapGates (k : ℕ) (π : Equiv.Perm (Fin k)) : List (Gate k) :=
  ((adjacentSwapFactors k π).reverse).map (adjSwapGate k)

/-- `binarySwapGates k π` implements `wirePermGate π` exactly. -/
theorem gateListProd_binarySwapGates (k : ℕ) (π : Equiv.Perm (Fin k)) :
    gateListProd (binarySwapGates k π) = wirePermGate π := by
  have haux : ∀ (l : List (Fin (k - 1))),
      gateListProd (l.reverse.map (adjSwapGate k)) =
        wirePermGate (l.map (adjSwapPerm k)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons i rest ih =>
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        gateListProd_append, gateListProd_cons, gateListProd_nil, one_mul, List.prod_cons]
      rw [ih, adjSwapGate_eq_wirePermGate, wirePermGate_mul]
  rw [binarySwapGates, haux, adjacentSwapFactors_prod]

/-- `binarySwapGates k π` uses at most `k * (k - 1) / 2` binary 2-qubit SWAP gates. -/
theorem length_binarySwapGates_le (k : ℕ) (π : Equiv.Perm (Fin k)) :
    (binarySwapGates k π).length ≤ k * (k - 1) / 2 := by
  simpa [binarySwapGates] using adjacentSwapFactors_length_le k π

end BinarySwapDecomposition

end Papers.arxiv_1708_06312
