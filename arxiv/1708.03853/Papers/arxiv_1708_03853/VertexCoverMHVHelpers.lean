module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, I. Vinod Reddy, "The
   Parameterized Complexity of Happy Colorings", arXiv:1708.03853v1,
   https://arxiv.org/abs/1708.03853v1. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1708_03853.Defs
public import Papers.arxiv_1708_03853.FPTFramework
public import Papers.arxiv_1708_03853.PartMatching
public import Papers.arxiv_1708_03853.Cographs
public import Papers.arxiv_1708_03853.NPCompleteness
public import Papers.arxiv_1708_03853.ModulatorMHE

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Bitmask Helpers and Precolored Independent-Set Matching Engine for `MHV`

This module provides the reusable bitmask helper `bitAt` (used by vertex-cover and clique-modulator
`MHV` algorithms) together with the Phase 1–2 forced-color and matching engine `mhvIpScore` for the
vertex-cover `MHV` half of Theorem 2 (`\ref{th-vc}`) of Misra–Reddy (`arXiv:1708.03853`).

## Main definitions

* `Papers.arxiv_1708_03853.bitAt`: bit extraction for subset masks of a modulator `X`.
* `Papers.arxiv_1708_03853.nbrParts`, `mhvPartPrecolors`, `mhvForced`, `mhvWeight`,
  `mhvIpScore`: neighborhood part projection, forced part colors, and bipartite matching score for
  precolored independent-set vertices.

## Main results

* `Papers.arxiv_1708_03853.exists_mask_for_pred`, `computableInPolyTime_bitAt`.
* `Papers.arxiv_1708_03853.mhvIpScore_attain`, `mhvIpScore_upper`: matching attainment and
  optimality for `mhvIpScore`.
* Polynomial-time computability of `nbrParts`, `mhvPartPrecolors`, `mhvForced`, and `mhvIpScore`.

## References

* Neeldhara Misra, I. Vinod Reddy, *The Parameterized Complexity of Happy Colorings*,
  arXiv:1708.03853 (2017), Theorem 2 and Theorem 3.
-/

namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### 1. Bitmask helper for modulator subsets -/

/-- The `i`-th bit of a subset mask `mask`. -/
def bitAt (mask i : ℕ) : Bool :=
  decide ((mask / 2 ^ i) % 2 = 1)

theorem exists_mask_for_pred (d : ℕ) (P : ℕ → Prop) :
    ∃ mask < 2 ^ d, ∀ i < d, bitAt mask i = true ↔ P i := by
  classical
  induction d with
  | zero => exact ⟨0, by simp, fun i hi => by omega⟩
  | succ k ih =>
    obtain ⟨m₀, hm₀, hbit⟩ := ih
    let b := if P k then 1 else 0
    let mask := m₀ + b * 2 ^ k
    have hlt : mask < 2 ^ (k + 1) := by
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
      have hb : b ≤ 1 := by dsimp only [b]; split_ifs <;> omega
      have hmul : b * 2 ^ k ≤ 2 ^ k := by
        simpa using Nat.mul_le_mul_right (2 ^ k) hb
      dsimp only [mask]; omega
    refine ⟨mask, hlt, fun i hi => ?_⟩
    unfold bitAt
    simp only [decide_eq_true_eq]
    by_cases hik : i < k
    · have hksub : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hik.le]
      have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
      have hdiv : mask / 2 ^ i = m₀ / 2 ^ i + b * 2 ^ (k - i) := by
        dsimp only [mask]
        rw [hksub, ← mul_assoc, Nat.add_mul_div_right _ _ hpos]
      have hdvd : 2 ∣ b * 2 ^ (k - i) := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - i ≠ 0)
        rw [hr, pow_succ]
        exact dvd_mul_of_dvd_right (dvd_mul_left 2 _) _
      rw [hdiv, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]
      simpa only [bitAt, decide_eq_true_eq] using hbit i hik
    · have hieq : i = k := by omega
      subst hieq
      have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
      have hdiv : mask / 2 ^ i = b := by
        dsimp only [mask]
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hm₀, zero_add]
      rw [hdiv]
      dsimp only [b]
      by_cases hP : P i <;> simp [hP]

theorem computableInPolyTime_bitAt :
    ComputableInPolyTime (fun p : ℕ × ℕ => bitAt p.1 p.2)
      (encPair encNat encUnary) encBool := by
  unfold bitAt
  have hdiv := ComputableInPolyTime.binary_div' (ComputableInPolyTime.fst _ _)
    (ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.snd _ _))
  have hmod := ComputableInPolyTime.binary_mod' hdiv (ComputableInPolyTime.const 2)
  exact ComputableInPolyTime.decide_eq' hmod (ComputableInPolyTime.const 1)

/-! ### 2. Vertex-cover `MHV` forced-color and matching definitions -/

/-- Active parts of `X` that contain at least one neighbor of `w`. -/
def nbrParts (G : Graph) (X : List ℕ) (code w : ℕ) : List ℕ :=
  (activeParts X.length code).filter fun p => decide (0 < partDeg G X code w p)

/-- Forced colors for part `p` coming from precolored vertices in `X_p` or in `N(Y ∩ X_p) ∩ I`. -/
def mhvPartPrecolors (x : HappyColoringInstance) (X I : List ℕ)
    (code mask p : ℕ) : List ℕ :=
  let fromX := ((List.range X.length).filter fun i =>
    decide (partOf X.length code i = p) && (x.precolorAt (X.getD i 0)).isSome).map fun i =>
      (x.precolorAt (X.getD i 0)).getD 0
  let fromI := (I.filter fun w =>
    (x.precolorAt w).isSome &&
    (List.range X.length).any fun i =>
      bitAt mask i && decide (partOf X.length code i = p) &&
      x.graph.adjBool w (X.getD i 0)).map fun w => (x.precolorAt w).getD 0
  fromX ++ fromI

/-- Forced color of part `p` in Phase 1 of the vertex-cover `MHV` algorithm. -/
def mhvForced (x : HappyColoringInstance) (X I : List ℕ)
    (code mask p : ℕ) : Option ℕ :=
  let cols := mhvPartPrecolors x X I code mask p
  if cols.isEmpty then none else some (cols.headD 0)

private def mhvFixedParts (x : HappyColoringInstance) (X I : List ℕ)
    (code mask : ℕ) : List ℕ :=
  (activeParts X.length code).filter fun p => (mhvForced x X I code mask p).isSome

private def mhvFreeParts (x : HappyColoringInstance) (X I : List ℕ)
    (code mask : ℕ) : List ℕ :=
  (activeParts X.length code).filter fun p => !(mhvForced x X I code mask p).isSome

private def mhvAvailColors (x : HappyColoringInstance) (X I Ip : List ℕ)
    (code mask : ℕ) : List ℕ :=
  let Fixed := mhvFixedParts x X I code mask
  let preI := dedupNat (Ip.map fun w => (x.precolorAt w).getD 0)
  preI.filter fun col => Fixed.all fun p => decide (mhvForced x X I code mask p ≠ some col)

/-- Number of precolored vertices in `Ip` with precolor `col` whose neighborhood lies nonempty
inside the single part `p`. -/
def mhvWeight (x : HappyColoringInstance) (X Ip : List ℕ)
    (code p col : ℕ) : ℕ :=
  (Ip.filter fun w =>
    decide (x.precolorAt w = some col) &&
    decide ((nbrParts x.graph X code w).length = 1) &&
    decide ((nbrParts x.graph X code w).headD 0 = p)).length

private def mhvRectWeights (x : HappyColoringInstance) (X I Ip : List ℕ)
    (code mask : ℕ) : List ℕ :=
  let Free := mhvFreeParts x X I code mask
  let avail := mhvAvailColors x X I Ip code mask
  Free.flatMap fun p => avail.map fun col => mhvWeight x X Ip code p col

/-- Optimal count of non-isolated precolored vertices in `Ip` that can be made happy by extending
the forced part colors of `(code, mask)` injectively to all active parts of `X`. -/
def mhvIpScore (x : HappyColoringInstance) (X I Ip : List ℕ) (code mask : ℕ) : ℕ :=
  let Fixed := mhvFixedParts x X I code mask
  let Free := mhvFreeParts x X I code mask
  let avail := mhvAvailColors x X I Ip code mask
  (Fixed.map fun p =>
    mhvWeight x X Ip code p ((mhvForced x X I code mask p).getD 0)).sum +
  maxMatchingRect x.numColors Fixed.length Free.length avail.length Ip.length
    (mhvRectWeights x X I Ip code mask)

/-! ### 3. Semantic API for `nbrParts`, `mhvForced`, `mhvWeight`, and `mhvIpScore` -/

theorem nodup_nbrParts (G : Graph) (X : List ℕ) (code w : ℕ) :
    (nbrParts G X code w).Nodup :=
  (nodup_activeParts _ _).filter _

theorem mem_activeParts_of_mem_nbrParts {G : Graph} {X : List ℕ} {code w p : ℕ}
    (h : p ∈ nbrParts G X code w) : p ∈ activeParts X.length code :=
  (List.mem_filter.mp h).1

theorem mem_nbrParts_iff {G : Graph} {X : List ℕ} {code w p : ℕ} (hd : 0 < X.length) :
    p ∈ nbrParts G X code w ↔
      ∃ i < X.length, partOf X.length code i = p ∧ G.adjBool w (X.getD i 0) = true := by
  unfold nbrParts
  simp only [List.mem_filter, decide_eq_true_eq, mem_activeParts_iff hd, partDeg_pos_iff]
  constructor
  · rintro ⟨_, i, hi, hp, hadj⟩; exact ⟨i, hi, hp, hadj⟩
  · rintro ⟨i, hi, hp, hadj⟩; exact ⟨⟨i, hi, hp⟩, i, hi, hp, hadj⟩

theorem mhvForced_of_mem {x : HappyColoringInstance} {X I : List ℕ}
    {code mask p col : ℕ} (h : mhvForced x X I code mask p = some col) :
    col ∈ mhvPartPrecolors x X I code mask p := by
  unfold mhvForced at h
  dsimp only at h
  set cols := mhvPartPrecolors x X I code mask p
  cases hc : cols.isEmpty with
  | true => rw [hc] at h; simp at h
  | false =>
    rw [hc] at h
    have heq : cols.headD 0 = col :=
      Option.some.inj (by simpa only [Bool.false_eq_true, ↓reduceIte] using h)
    rw [← heq]
    cases hl : cols with
    | nil => simp [hl] at hc
    | cons a t => simp

theorem mhvForced_isSome_iff {x : HappyColoringInstance} {X I : List ℕ}
    {code mask p : ℕ} :
    (mhvForced x X I code mask p).isSome = true ↔
      ∃ col, col ∈ mhvPartPrecolors x X I code mask p := by
  unfold mhvForced
  dsimp only
  set cols := mhvPartPrecolors x X I code mask p
  cases hc : cols with
  | nil => simp
  | cons a t => simp

theorem mem_mhvPartPrecolors_iff {x : HappyColoringInstance} {X I : List ℕ}
    {code mask p col : ℕ} :
    col ∈ mhvPartPrecolors x X I code mask p ↔
      (∃ i < X.length, partOf X.length code i = p ∧ x.precolorAt (X.getD i 0) = some col) ∨
      (∃ w ∈ I, x.precolorAt w = some col ∧
        ∃ i < X.length, bitAt mask i = true ∧ partOf X.length code i = p ∧
          x.graph.adjBool w (X.getD i 0) = true) := by
  unfold mhvPartPrecolors
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro (⟨i, ⟨hi, hp, hsome⟩, hget⟩ | ⟨w, ⟨hwI, hsome, i, hi, ⟨hb, hp⟩, hadj⟩, hget⟩)
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
      rw [hc, Option.getD_some] at hget
      exact Or.inl ⟨i, hi, hp, hget ▸ hc⟩
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
      rw [hc, Option.getD_some] at hget
      exact Or.inr ⟨w, hwI, hget ▸ hc, i, hi, hb, hp, hadj⟩
  · rintro (⟨i, hi, hp, hpc⟩ | ⟨w, hwI, hpc, i, hi, hb, hp, hadj⟩)
    · exact Or.inl ⟨i, ⟨hi, hp, by simp only [hpc, Option.isSome_some]⟩,
        by simp only [hpc, Option.getD_some]⟩
    · exact Or.inr ⟨w, ⟨hwI, by simp only [hpc, Option.isSome_some], i, hi, ⟨hb, hp⟩, hadj⟩,
        by simp only [hpc, Option.getD_some]⟩

theorem mhvWeight_le_length {x : HappyColoringInstance} {X Ip : List ℕ} {code p col : ℕ} :
    mhvWeight x X Ip code p col ≤ Ip.length :=
  List.length_filter_le _ _

theorem mhvWeight_eq_card_filter {x : HappyColoringInstance} {X Ip : List ℕ}
    (hIp_nodup : Ip.Nodup) (hIpV : ∀ w ∈ Ip, w ∈ x.graph.vertices)
    {code p col : ℕ} :
    mhvWeight x X Ip code p col =
      (Finset.univ.filter fun v : {v // v ∈ x.graph.vertices} =>
        v.1 ∈ Ip ∧ x.precolorAt v.1 = some col ∧
        (nbrParts x.graph X code v.1).length = 1 ∧
        (nbrParts x.graph X code v.1).headD 0 = p).card := by
  classical
  unfold mhvWeight
  rw [← List.toFinset_card_of_nodup (hIp_nodup.filter _)]
  refine Finset.card_bij
    (fun w hw => ⟨w, hIpV w (List.mem_filter.mp (List.mem_toFinset.mp hw)).1⟩) ?_ ?_ ?_
  · intro w hw
    have hf := List.mem_filter.mp (List.mem_toFinset.mp hw)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.1, hf.2.1.1, hf.2.1.2, hf.2.2⟩
  · intro _ _ _ _ heq; exact congrArg Subtype.val heq
  · intro v hv
    obtain ⟨hvIp, hpc, hlen1, hhead⟩ := (Finset.mem_filter.mp hv).2
    refine ⟨v.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hvIp, ?_⟩), Subtype.ext rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hpc, hlen1⟩, hhead⟩

theorem mhvIpScore_attain {x : HappyColoringInstance} {X I Ip : List ℕ} {code mask : ℕ}
    (hℓpos : 0 < x.numColors)
    (hvp_col : ∀ v ∈ x.graph.vertices, ∀ col, x.precolorAt v = some col → col < x.numColors)
    (hXV : ∀ u ∈ X, u ∈ x.graph.vertices) (hIV : ∀ w ∈ I, w ∈ x.graph.vertices)
    (hIpV : ∀ w ∈ Ip, w ∈ x.graph.vertices)
    (hIp_pre : ∀ w ∈ Ip, (x.precolorAt w).isSome = true)
    (hlen_le : (activeParts X.length code).length ≤ x.numColors)
    (hpair_ok : ∀ p₁ ∈ activeParts X.length code, ∀ p₂ ∈ activeParts X.length code,
      p₁ ≠ p₂ → ∀ c₁ c₂, mhvForced x X I code mask p₁ = some c₁ →
        mhvForced x X I code mask p₂ = some c₂ → c₁ ≠ c₂) :
    ∃ φ : ℕ → Fin x.numColors,
      (∀ p₁ ∈ activeParts X.length code, ∀ p₂ ∈ activeParts X.length code,
        φ p₁ = φ p₂ → p₁ = p₂) ∧
      (∀ p ∈ activeParts X.length code, ∀ col,
        mhvForced x X I code mask p = some col → (φ p).1 = col) ∧
      (∑ p ∈ (activeParts X.length code).toFinset, mhvWeight x X Ip code p (φ p).1) =
        mhvIpScore x X I Ip code mask := by
  classical
  set parts := activeParts X.length code
  set Fixed := mhvFixedParts x X I code mask
  set Free := mhvFreeParts x X I code mask
  set avail := mhvAvailColors x X I Ip code mask
  have hFix_nodup : Fixed.Nodup := (nodup_activeParts _ _).filter _
  have hFree_nodup : Free.Nodup := (nodup_activeParts _ _).filter _
  have hAvail_nodup : avail.Nodup := (nodup_dedupNat _).filter _
  have hsplit : parts.toFinset = Fixed.toFinset ∪ Free.toFinset := by
    ext p
    simp only [Finset.mem_union, List.mem_toFinset, parts, Fixed, Free,
      mhvFixedParts, mhvFreeParts, List.mem_filter, Bool.not_eq_true']
    cases (mhvForced x X I code mask p).isSome <;> simp
  have hdisj_FF : Disjoint Fixed.toFinset Free.toFinset := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have ha := (List.mem_filter.mp (List.mem_toFinset.mp h1)).2
    have hb := (List.mem_filter.mp (List.mem_toFinset.mp h2)).2
    simp [ha] at hb
  have hlen_FF : Fixed.length + Free.length ≤ x.numColors := by
    have hcard : Fixed.length + Free.length = parts.length := by
      rw [← List.toFinset_card_of_nodup hFix_nodup,
        ← List.toFinset_card_of_nodup hFree_nodup,
        ← Finset.card_union_of_disjoint hdisj_FF, ← hsplit,
        List.toFinset_card_of_nodup (nodup_activeParts _ _)]
    omega
  obtain ⟨φ, hφ_inj', hφ_fix', hφ_sum⟩ := optPartColors_attain
    (forced := mhvForced x X I code mask)
    (W := mhvWeight x X Ip code) (rectWeights := mhvRectWeights x X I Ip code mask)
    hℓpos hFix_nodup hFree_nodup hAvail_nodup
    (fun p hp hfree => Finset.disjoint_left.mp hdisj_FF
      (List.mem_toFinset.mpr hp) (List.mem_toFinset.mpr hfree))
    hlen_FF
    (fun p hp => by
      obtain ⟨col, hcol⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp hp).2
      rcases mem_mhvPartPrecolors_iff.mp (mhvForced_of_mem hcol) with
        ⟨i, hi, _, hpc⟩ | ⟨w, hwI, hpc, _⟩
      · have hXi := hXV (X.getD i 0)
          (by rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)
        exact ⟨col, hvp_col _ hXi col hpc, hcol⟩
      · exact ⟨col, hvp_col w (hIV w hwI) col hpc, hcol⟩)
    (fun p₁ hp₁ p₂ hp₂ col hc1 hc2 => by
      by_contra hne
      exact hpair_ok p₁ (List.mem_filter.mp hp₁).1 p₂ (List.mem_filter.mp hp₂).1
        hne col col hc1 hc2 rfl)
    (fun c hc => by
      have hc' := mem_dedupNat.mp (List.mem_filter.mp hc).1
      obtain ⟨w, hwIp, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨col, hpc⟩ := Option.isSome_iff_exists.mp (hIp_pre w hwIp)
      rw [hpc, Option.getD_some]
      exact hvp_col w (hIpV w hwIp) col hpc)
    (fun p hp col hforc hmem => by
      have hall := List.all_eq_true.mp (List.mem_filter.mp hmem).2 p hp
      exact absurd hforc (of_decide_eq_true hall))
    (fun _ _ _ _ => mhvWeight_le_length)
    (fun r hr j hj => getD_flatMap_map Free avail (mhvWeight x X Ip code) r j hr hj 0 0)
  have hmem_FF : ∀ p ∈ parts, p ∈ Fixed ++ Free := fun p hp => by
    have : p ∈ Fixed.toFinset ∪ Free.toFinset := hsplit ▸ List.mem_toFinset.mpr hp
    rcases Finset.mem_union.mp this with h | h
    · exact List.mem_append_left _ (List.mem_toFinset.mp h)
    · exact List.mem_append_right _ (List.mem_toFinset.mp h)
  refine ⟨φ, fun p₁ hp₁ p₂ hp₂ heq => hφ_inj' p₁ (hmem_FF p₁ hp₁) p₂ (hmem_FF p₂ hp₂) heq,
    fun p hp col hforc => hφ_fix' p (List.mem_filter.mpr ⟨hp, by simp [hforc]⟩) col hforc, ?_⟩
  unfold mhvIpScore
  dsimp only
  rw [hsplit, Finset.sum_union hdisj_FF]
  have hbase : (∑ p ∈ Fixed.toFinset, mhvWeight x X Ip code p (φ p).1) =
      (Fixed.map fun p =>
        mhvWeight x X Ip code p ((mhvForced x X I code mask p).getD 0)).sum := by
    rw [sum_map_eq_sum_toFinset_nodup hFix_nodup]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hf := List.mem_filter.mp (List.mem_toFinset.mp hp)
    obtain ⟨col, hcol⟩ := Option.isSome_iff_exists.mp hf.2
    rw [hφ_fix' p (List.mem_toFinset.mp hp) col hcol, hcol, Option.getD_some]
  have hfree_eq : (∑ p ∈ Free.toFinset, mhvWeight x X Ip code p (φ p).1) =
      ∑ p ∈ Free.toFinset,
        if (φ p).1 ∈ avail then mhvWeight x X Ip code p (φ p).1 else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hav : (φ p).1 ∈ avail
    · simp only [hav, ↓reduceIte]
    · simp only [hav, ↓reduceIte]
      unfold mhvWeight
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro w hwIp hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      apply hav
      unfold avail mhvAvailColors
      rw [List.mem_filter, List.all_eq_true]
      refine ⟨mem_dedupNat.mpr (List.mem_map.mpr
        ⟨w, hwIp, by rw [hcond.1.1, Option.getD_some]⟩), fun q hq => ?_⟩
      simp only [decide_eq_true_eq]
      intro hfq
      have hφq : (φ q).1 = (φ p).1 := hφ_fix' q hq (φ p).1 hfq
      have hqp : q = p := hφ_inj' q (List.mem_append_left _ hq)
        p (List.mem_append_right _ (List.mem_toFinset.mp hp)) (Fin.ext hφq)
      exact Finset.disjoint_left.mp hdisj_FF (List.mem_toFinset.mpr hq) (hqp ▸ hp)
  rw [hbase, hfree_eq, hφ_sum]

theorem mhvIpScore_upper {x : HappyColoringInstance} {X I Ip : List ℕ} {code mask : ℕ}
    (hvp_col : ∀ v ∈ x.graph.vertices, ∀ col, x.precolorAt v = some col → col < x.numColors)
    (hXV : ∀ u ∈ X, u ∈ x.graph.vertices) (hIV : ∀ w ∈ I, w ∈ x.graph.vertices)
    (hIpV : ∀ w ∈ Ip, w ∈ x.graph.vertices)
    (hIp_pre : ∀ w ∈ Ip, (x.precolorAt w).isSome = true)
    (φ : ℕ → Fin x.numColors)
    (hφ_inj : ∀ p₁ ∈ activeParts X.length code, ∀ p₂ ∈ activeParts X.length code,
      φ p₁ = φ p₂ → p₁ = p₂)
    (hφ_fix : ∀ p ∈ activeParts X.length code, ∀ col,
      mhvForced x X I code mask p = some col → (φ p).1 = col) :
    (∑ p ∈ (activeParts X.length code).toFinset, mhvWeight x X Ip code p (φ p).1) ≤
      mhvIpScore x X I Ip code mask := by
  classical
  set parts := activeParts X.length code
  set Fixed := mhvFixedParts x X I code mask
  set Free := mhvFreeParts x X I code mask
  set avail := mhvAvailColors x X I Ip code mask
  have hFix_nodup : Fixed.Nodup := (nodup_activeParts _ _).filter _
  have hFree_nodup : Free.Nodup := (nodup_activeParts _ _).filter _
  have hAvail_nodup : avail.Nodup := (nodup_dedupNat _).filter _
  have hsplit : parts.toFinset = Fixed.toFinset ∪ Free.toFinset := by
    ext p
    simp only [Finset.mem_union, List.mem_toFinset, parts, Fixed, Free,
      mhvFixedParts, mhvFreeParts, List.mem_filter, Bool.not_eq_true']
    cases (mhvForced x X I code mask p).isSome <;> simp
  have hdisj_FF : Disjoint Fixed.toFinset Free.toFinset := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have ha := (List.mem_filter.mp (List.mem_toFinset.mp h1)).2
    have hb := (List.mem_filter.mp (List.mem_toFinset.mp h2)).2
    simp [ha] at hb
  unfold mhvIpScore
  dsimp only
  rw [hsplit, Finset.sum_union hdisj_FF]
  have hbase : (∑ p ∈ Fixed.toFinset, mhvWeight x X Ip code p (φ p).1) =
      (Fixed.map fun p =>
        mhvWeight x X Ip code p ((mhvForced x X I code mask p).getD 0)).sum := by
    rw [sum_map_eq_sum_toFinset_nodup hFix_nodup]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hf := List.mem_filter.mp (List.mem_toFinset.mp hp)
    obtain ⟨col, hcol⟩ := Option.isSome_iff_exists.mp hf.2
    rw [hφ_fix p hf.1 col hcol, hcol, Option.getD_some]
  rw [hbase]
  refine Nat.add_le_add_left ?_ _
  have hfree_eq : (∑ p ∈ Free.toFinset, mhvWeight x X Ip code p (φ p).1) =
      ∑ p ∈ Free.toFinset,
        if (φ p).1 ∈ avail then mhvWeight x X Ip code p (φ p).1 else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hav : (φ p).1 ∈ avail
    · simp only [hav, ↓reduceIte]
    · simp only [hav, ↓reduceIte]
      unfold mhvWeight
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro w hwIp hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      apply hav
      unfold avail mhvAvailColors
      rw [List.mem_filter, List.all_eq_true]
      refine ⟨mem_dedupNat.mpr (List.mem_map.mpr
        ⟨w, hwIp, by rw [hcond.1.1, Option.getD_some]⟩), fun q hq => ?_⟩
      simp only [decide_eq_true_eq]
      intro hfq
      have hq_parts : q ∈ parts := (List.mem_filter.mp hq).1
      have hp_parts : p ∈ parts := (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
      have hφq : (φ q).1 = (φ p).1 := hφ_fix q hq_parts (φ p).1 hfq
      have hqp : q = p := hφ_inj q hq_parts p hp_parts (Fin.ext hφq)
      exact Finset.disjoint_left.mp hdisj_FF (List.mem_toFinset.mpr hq) (hqp ▸ hp)
  rw [hfree_eq]
  refine optPartColors_upper (forced := mhvForced x X I code mask)
    (W := mhvWeight x X Ip code) (rectWeights := mhvRectWeights x X I Ip code mask)
    hFix_nodup hFree_nodup hAvail_nodup
    (fun p hp hfree => Finset.disjoint_left.mp hdisj_FF
      (List.mem_toFinset.mpr hp) (List.mem_toFinset.mpr hfree))
    (fun p hp => by
      obtain ⟨col, hcol⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp hp).2
      rcases mem_mhvPartPrecolors_iff.mp (mhvForced_of_mem hcol) with
        ⟨i, hi, _, hpc⟩ | ⟨w, hwI, hpc, _⟩
      · have hXi := hXV (X.getD i 0)
          (by rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)
        exact ⟨col, hvp_col _ hXi col hpc, hcol⟩
      · exact ⟨col, hvp_col w (hIV w hwI) col hpc, hcol⟩)
    (fun c hc => by
      have hc' := mem_dedupNat.mp (List.mem_filter.mp hc).1
      obtain ⟨w, hwIp, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨col, hpc⟩ := Option.isSome_iff_exists.mp (hIp_pre w hwIp)
      rw [hpc, Option.getD_some]
      exact hvp_col w (hIpV w hwIp) col hpc)
    (fun p hp col hforc hmem => by
      have hall := List.all_eq_true.mp (List.mem_filter.mp hmem).2 p hp
      exact absurd hforc (of_decide_eq_true hall))
    (fun _ _ _ _ => mhvWeight_le_length)
    (fun r hr j hj => getD_flatMap_map Free avail (mhvWeight x X Ip code) r j hr hj 0 0)
    (fun p₁ hp₁ p₂ hp₂ heq => by
      have hp1 : p₁ ∈ parts := by
        rcases List.mem_append.mp hp₁ with h | h <;> exact (List.mem_filter.mp h).1
      have hp2 : p₂ ∈ parts := by
        rcases List.mem_append.mp hp₂ with h | h <;> exact (List.mem_filter.mp h).1
      exact hφ_inj p₁ hp1 p₂ hp2 heq)
    (fun p hp col hforc => hφ_fix p (List.mem_filter.mp hp).1 col hforc)

/-! ### 4. Polynomial-time computability of helper routines -/

theorem computableInPolyTime_nbrParts :
    ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × ℕ) × ℕ => nbrParts q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) (encList encUnary) := by
  unfold nbrParts
  let encQ := encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat
  have hX : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hcode : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.2)
      encQ encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hparts := computableInPolyTime_activeParts.comp
    (((ComputableInPolyTime.length_list encNat).comp hX).prod hcode)
  refine ComputableInPolyTime.filterWithInput hparts ?_
  let encR := encPair encQ encUnary
  have hdeg : ComputableInPolyTime
      (fun r : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ =>
        partDeg r.1.1.1.1 r.1.1.1.2 r.1.1.2 r.1.2 r.2) encR encUnary :=
    (computableInPolyTime_partDeg.comp
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _)))).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.binary_lt.comp
    ((ComputableInPolyTime.const 0).prod (ComputableInPolyTime.unary_to_binary.comp hdeg))

theorem computableInPolyTime_mhvPartPrecolors :
    ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ =>
        mhvPartPrecolors q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair (encPair (encPair encHappyColoringInstance (encList encNat))
        (encList encNat)) (encPair encNat encNat)) encUnary) (encList encNat) := by
  unfold mhvPartPrecolors
  let encQ := encPair (encPair (encPair (encPair encHappyColoringInstance (encList encNat))
    (encList encNat)) (encPair encNat encNat)) encUnary
  have hx : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.1.1)
      encQ encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hX : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hI : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hcode : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.1)
      encQ encNat :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hmask : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.2)
      encQ encNat :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hpU : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ => q.2)
      encQ encUnary := ComputableInPolyTime.snd _ _
  have hdU := (ComputableInPolyTime.length_list encNat).comp hX
  have hrng := ComputableInPolyTime.range.comp hdU
  have hfromX : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ =>
        ((List.range q.1.1.1.2.length).filter fun i =>
          decide (partOf q.1.1.1.2.length q.1.2.1 i = q.2) &&
            (q.1.1.1.1.precolorAt (q.1.1.1.2.getD i 0)).isSome).map fun i =>
          (q.1.1.1.1.precolorAt (q.1.1.1.2.getD i 0)).getD 0) encQ (encList encNat) := by
    have hfilt : ComputableInPolyTime
        (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ =>
          (List.range q.1.1.1.2.length).filter fun i =>
            decide (partOf q.1.1.1.2.length q.1.2.1 i = q.2) &&
              (q.1.1.1.1.precolorAt (q.1.1.1.2.getD i 0)).isSome) encQ (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput hrng ?_
      let encR := encPair encQ encUnary
      have hq : ComputableInPolyTime
          (fun r : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => r.1)
          encR encQ := ComputableInPolyTime.fst _ _
      have hiU : ComputableInPolyTime
          (fun r : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => r.2)
          encR encUnary := ComputableInPolyTime.snd _ _
      have hpart := computableInPolyTime_partOf.comp
        (((hdU.comp hq).prod (hcode.comp hq)).prod hiU)
      have hXi := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hX.comp hq)
        (ComputableInPolyTime.unary_to_binary.comp hiU)
      have hpc := computableInPolyTime_precolorAt.comp ((hx.comp hq).prod hXi)
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.decide_eq' hpart
          (ComputableInPolyTime.unary_to_binary.comp (hpU.comp hq)))
        (ComputableInPolyTime.optionIsSome (encB := encNat) hpc)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    let encR := encPair encQ encUnary
    have hq : ComputableInPolyTime
        (fun r : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => r.1)
        encR encQ := ComputableInPolyTime.fst _ _
    have hiU : ComputableInPolyTime
        (fun r : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => r.2)
        encR encUnary := ComputableInPolyTime.snd _ _
    have hXi := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hX.comp hq)
      (ComputableInPolyTime.unary_to_binary.comp hiU)
    exact ComputableInPolyTime.optionGetDWithInput
      (computableInPolyTime_precolorAt.comp ((hx.comp hq).prod hXi))
      (ComputableInPolyTime.const 0)
  have hfromI : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ =>
        (q.1.1.2.filter fun w =>
          (q.1.1.1.1.precolorAt w).isSome &&
          (List.range q.1.1.1.2.length).any fun i =>
            bitAt q.1.2.2 i && decide (partOf q.1.1.1.2.length q.1.2.1 i = q.2) &&
            q.1.1.1.1.graph.adjBool w (q.1.1.1.2.getD i 0)).map fun w =>
          (q.1.1.1.1.precolorAt w).getD 0) encQ (encList encNat) := by
    have hfilt : ComputableInPolyTime
        (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ =>
          q.1.1.2.filter fun w =>
            (q.1.1.1.1.precolorAt w).isSome &&
            (List.range q.1.1.1.2.length).any fun i =>
              bitAt q.1.2.2 i && decide (partOf q.1.1.1.2.length q.1.2.1 i = q.2) &&
              q.1.1.1.1.graph.adjBool w (q.1.1.1.2.getD i 0)) encQ (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hI ?_
      let encR := encPair encQ encNat
      have hq : ComputableInPolyTime
          (fun r : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => r.1)
          encR encQ := ComputableInPolyTime.fst _ _
      have hw : ComputableInPolyTime
          (fun r : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => r.2)
          encR encNat := ComputableInPolyTime.snd _ _
      have hpc := ComputableInPolyTime.optionIsSome (encB := encNat)
        (computableInPolyTime_precolorAt.comp ((hx.comp hq).prod hw))
      have hany : ComputableInPolyTime
          (fun r : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
            (List.range r.1.1.1.1.2.length).any fun i =>
              bitAt r.1.1.2.2 i && decide (partOf r.1.1.1.1.2.length r.1.1.2.1 i = r.1.2) &&
              r.1.1.1.1.1.graph.adjBool r.2 (r.1.1.1.1.2.getD i 0)) encR encBool := by
        refine ComputableInPolyTime.anyWithInput (hrng.comp hq) ?_
        let encS := encPair encR encUnary
        have hr : ComputableInPolyTime
            (fun s : (((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ =>
              s.1) encS encR := ComputableInPolyTime.fst _ _
        have hiU : ComputableInPolyTime
            (fun s : (((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ =>
              s.2) encS encUnary := ComputableInPolyTime.snd _ _
        have hbit := computableInPolyTime_bitAt.comp ((hmask.comp (hq.comp hr)).prod hiU)
        have hpart := computableInPolyTime_partOf.comp
          (((hdU.comp (hq.comp hr)).prod (hcode.comp (hq.comp hr))).prod hiU)
        have hpeq := ComputableInPolyTime.decide_eq' hpart
          (ComputableInPolyTime.unary_to_binary.comp (hpU.comp (hq.comp hr)))
        have hXi := ComputableInPolyTime.listGetD_binary (encA := encNat) 0
          (hX.comp (hq.comp hr)) (ComputableInPolyTime.unary_to_binary.comp hiU)
        have hadj := Graph.computableInPolyTime_adjBool_comp
          (computableInPolyTime_graph.comp (hx.comp (hq.comp hr))) (hw.comp hr) hXi
        exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hbit hpeq) hadj
      exact ComputableInPolyTime.bool_and' hpc hany
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    exact ComputableInPolyTime.optionGetDWithInput
      (computableInPolyTime_precolorAt.comp
        ((hx.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
      (ComputableInPolyTime.const 0)
  exact (ComputableInPolyTime.listAppend' hfromX hfromI).of_enc_eq fun _ => rfl

theorem computableInPolyTime_mhvForced :
    ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ =>
        mhvForced q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair (encPair (encPair encHappyColoringInstance (encList encNat))
        (encList encNat)) (encPair encNat encNat)) encUnary) (encOption encNat) := by
  unfold mhvForced
  have hcols := computableInPolyTime_mhvPartPrecolors
  have hemp :=
    (ComputableInPolyTime.listIsEmpty (encA := encNat) (encL := encList encNat)).comp hcols
  have hhead :=
    (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hcols
  exact ComputableInPolyTime.ite hemp (ComputableInPolyTime.const none)
    ((ComputableInPolyTime.optionSome _).comp hhead)

private theorem computableInPolyTime_mhvFixedParts :
    ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) =>
        mhvFixedParts q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encPair (encPair (encPair encHappyColoringInstance (encList encNat)) (encList encNat))
        (encPair encNat encNat)) (encList encUnary) := by
  unfold mhvFixedParts
  let encQ := encPair (encPair (encPair encHappyColoringInstance (encList encNat))
    (encList encNat)) (encPair encNat encNat)
  have hX : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) => q.1.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hcode : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) => q.2.1) encQ encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hparts := computableInPolyTime_activeParts.comp
    (((ComputableInPolyTime.length_list encNat).comp hX).prod hcode)
  exact ComputableInPolyTime.filterWithInput hparts
    (ComputableInPolyTime.optionIsSome (encB := encNat) computableInPolyTime_mhvForced)

private theorem computableInPolyTime_mhvFreeParts :
    ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) =>
        mhvFreeParts q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encPair (encPair (encPair encHappyColoringInstance (encList encNat)) (encList encNat))
        (encPair encNat encNat)) (encList encUnary) := by
  unfold mhvFreeParts
  let encQ := encPair (encPair (encPair encHappyColoringInstance (encList encNat))
    (encList encNat)) (encPair encNat encNat)
  have hX : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) => q.1.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hcode : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) => q.2.1) encQ encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hparts := computableInPolyTime_activeParts.comp
    (((ComputableInPolyTime.length_list encNat).comp hX).prod hcode)
  exact ComputableInPolyTime.filterWithInput hparts
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.optionIsSome (encB := encNat) computableInPolyTime_mhvForced))

private theorem computableInPolyTime_mhvAvailColors :
    ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        mhvAvailColors q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2 q.1.2.1 q.1.2.2)
      (encPair (encPair (encPair (encPair encHappyColoringInstance (encList encNat))
        (encList encNat)) (encPair encNat encNat)) (encList encNat)) (encList encNat) := by
  unfold mhvAvailColors
  let encBase := encPair (encPair (encPair encHappyColoringInstance (encList encNat))
    (encList encNat)) (encPair encNat encNat)
  let encQ := encPair encBase (encList encNat)
  have hb : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ => q.1)
      encQ encBase := ComputableInPolyTime.fst _ _
  have hIp : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ => q.2)
      encQ (encList encNat) := ComputableInPolyTime.snd _ _
  have hx : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ => q.1.1.1.1)
      encQ encHappyColoringInstance :=
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))).comp hb
  have hFixed : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        mhvFixedParts q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2) encQ (encList encUnary) :=
    (computableInPolyTime_mhvFixedParts.comp hb).of_enc_eq fun _ => rfl
  have hpreI : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        dedupNat (q.2.map fun w => (q.1.1.1.1.precolorAt w).getD 0)) encQ (encList encNat) := by
    refine computableInPolyTime_dedupNat.comp (ComputableInPolyTime.mapWithInput hIp ?_)
    exact ComputableInPolyTime.optionGetDWithInput
      (computableInPolyTime_precolorAt.comp
        ((hx.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
      (ComputableInPolyTime.const 0)
  refine ComputableInPolyTime.filterWithInput hpreI ?_
  refine ComputableInPolyTime.allWithInput (hFixed.comp (ComputableInPolyTime.fst _ _)) ?_
  let encT := encPair (encPair encQ encNat) encUnary
  have hq : ComputableInPolyTime
      (fun t : (((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ =>
        t.1.1) encT encQ := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hcol : ComputableInPolyTime
      (fun t : (((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ =>
        t.1.2) encT encNat := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hp : ComputableInPolyTime
      (fun t : (((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ =>
        t.2) encT encUnary := ComputableInPolyTime.snd _ _
  have hft : ComputableInPolyTime
      (fun t : (((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ =>
        mhvForced t.1.1.1.1.1.1 t.1.1.1.1.1.2 t.1.1.1.1.2 t.1.1.1.2.1 t.1.1.1.2.2 t.2)
      encT (encOption encNat) :=
    (computableInPolyTime_mhvForced.comp ((hb.comp hq).prod hp)).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.decide_eq' hft ((ComputableInPolyTime.optionSome _).comp hcol))

private theorem computableInPolyTime_mhvWeight :
    ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) =>
        mhvWeight q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encPair (encPair (encPair (encPair encHappyColoringInstance (encList encNat))
        (encList encNat)) encNat) (encPair encUnary encNat)) encNat := by
  unfold mhvWeight
  let encQ := encPair (encPair (encPair (encPair encHappyColoringInstance (encList encNat))
    (encList encNat)) encNat) (encPair encUnary encNat)
  have hx : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.1.1)
      encQ encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hX : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hIp : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hcode : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.2)
      encQ encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hpU : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) => q.2.1)
      encQ encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hcol : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) => q.2.2)
      encQ encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  refine ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encNat).comp (ComputableInPolyTime.filterWithInput hIp ?_))
  let encR := encPair encQ encNat
  have hq : ComputableInPolyTime
      (fun r : ((((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => r.1)
      encR encQ := ComputableInPolyTime.fst _ _
  have hw : ComputableInPolyTime
      (fun r : ((((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => r.2)
      encR encNat := ComputableInPolyTime.snd _ _
  have hpc := ComputableInPolyTime.decide_eq'
    (computableInPolyTime_precolorAt.comp ((hx.comp hq).prod hw))
    ((ComputableInPolyTime.optionSome _).comp (hcol.comp hq))
  have hnbr : ComputableInPolyTime
      (fun r : ((((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ)) × ℕ =>
        nbrParts r.1.1.1.1.1.graph r.1.1.1.1.2 r.1.1.2 r.2) encR (encList encUnary) :=
    (computableInPolyTime_nbrParts.comp
      ((((computableInPolyTime_graph.comp (hx.comp hq)).prod (hX.comp hq)).prod
        (hcode.comp hq)).prod hw)).of_enc_eq fun _ => rfl
  have hlen1 := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encUnary).comp hnbr))
    (ComputableInPolyTime.const 1)
  have hhead := ComputableInPolyTime.decide_eq'
    ((ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp hnbr)
    (hpU.comp hq)
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hpc hlen1) hhead

private theorem computableInPolyTime_mhvRectWeights :
    ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        mhvRectWeights q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2 q.1.2.1 q.1.2.2)
      (encPair (encPair (encPair (encPair encHappyColoringInstance (encList encNat))
        (encList encNat)) (encPair encNat encNat)) (encList encNat)) (encList encNat) := by
  unfold mhvRectWeights
  let encBase := encPair (encPair (encPair encHappyColoringInstance (encList encNat))
    (encList encNat)) (encPair encNat encNat)
  let encQ := encPair encBase (encList encNat)
  have hFree : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        mhvFreeParts q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2) encQ (encList encUnary) :=
    (computableInPolyTime_mhvFreeParts.comp (ComputableInPolyTime.fst _ _)).of_enc_eq fun _ => rfl
  refine ComputableInPolyTime.flatMapWithInput hFree ?_
  refine ComputableInPolyTime.mapWithInput
    (computableInPolyTime_mhvAvailColors.comp (ComputableInPolyTime.fst _ _)) ?_
  let encT := encPair (encPair encQ encUnary) encNat
  have hq : ComputableInPolyTime
      (fun t : (((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ =>
        t.1.1) encT encQ := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hp : ComputableInPolyTime
      (fun t : (((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ =>
        t.1.2) encT encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hcol : ComputableInPolyTime
      (fun t : (((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ =>
        t.2) encT encNat := ComputableInPolyTime.snd _ _
  have hxX : ComputableInPolyTime
      (fun t : (((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ =>
        (t.1.1.1.1.1.1, t.1.1.1.1.1.2))
      encT (encPair encHappyColoringInstance (encList encNat)) :=
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))).comp hq
  have hIp : ComputableInPolyTime
      (fun t : (((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ =>
        t.1.1.2) encT (encList encNat) := (ComputableInPolyTime.snd _ _).comp hq
  have hcode : ComputableInPolyTime
      (fun t : (((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ) × ℕ =>
        t.1.1.1.2.1) encT encNat :=
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.fst _ _))).comp hq
  exact (computableInPolyTime_mhvWeight.comp
    (((hxX.prod hIp).prod hcode).prod (hp.prod hcol))).of_enc_eq fun _ => rfl

theorem computableInPolyTime_mhvIpScore :
    ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        mhvIpScore q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2 q.1.2.1 q.1.2.2)
      (encPair (encPair (encPair (encPair encHappyColoringInstance (encList encNat))
        (encList encNat)) (encPair encNat encNat)) (encList encNat)) encNat := by
  unfold mhvIpScore
  let encBase := encPair (encPair (encPair encHappyColoringInstance (encList encNat))
    (encList encNat)) (encPair encNat encNat)
  let encQ := encPair encBase (encList encNat)
  have hb : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ => q.1)
      encQ encBase := ComputableInPolyTime.fst _ _
  have hIp : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ => q.2)
      encQ (encList encNat) := ComputableInPolyTime.snd _ _
  have hx : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ => q.1.1.1.1)
      encQ encHappyColoringInstance :=
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))).comp hb
  have hX : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ => q.1.1.1.2)
      encQ (encList encNat) :=
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))).comp hb
  have hcode : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ => q.1.2.1)
      encQ encNat :=
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp hb
  have hFixed : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        mhvFixedParts q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2) encQ (encList encUnary) :=
    (computableInPolyTime_mhvFixedParts.comp hb).of_enc_eq fun _ => rfl
  have hFree : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        mhvFreeParts q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2) encQ (encList encUnary) :=
    (computableInPolyTime_mhvFreeParts.comp hb).of_enc_eq fun _ => rfl
  have havail : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        mhvAvailColors q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2 q.1.2.1 q.1.2.2) encQ (encList encNat) :=
    computableInPolyTime_mhvAvailColors
  have hscoreFixed : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        ((mhvFixedParts q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2).map fun p =>
          mhvWeight q.1.1.1.1 q.1.1.1.2 q.2 q.1.2.1 p
            ((mhvForced q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2 p).getD 0)).sum)
      encQ encNat := by
    refine ComputableInPolyTime.binary_sum.comp (ComputableInPolyTime.mapWithInput hFixed ?_)
    let encR := encPair encQ encUnary
    have hq : ComputableInPolyTime
        (fun r : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ => r.1)
        encR encQ := ComputableInPolyTime.fst _ _
    have hp : ComputableInPolyTime
        (fun r : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ => r.2)
        encR encUnary := ComputableInPolyTime.snd _ _
    have hforc := (computableInPolyTime_mhvForced.comp ((hb.comp hq).prod hp)).of_enc_eq
      fun _ => rfl
    have hfcol := ComputableInPolyTime.optionGetDWithInput hforc (ComputableInPolyTime.const 0)
    exact (computableInPolyTime_mhvWeight.comp
      (((((hx.comp hq).prod (hX.comp hq)).prod (hIp.comp hq)).prod (hcode.comp hq)).prod
        (hp.prod hfcol))).of_enc_eq fun _ => rfl
  have hscoreFree : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ =>
        maxMatchingRect q.1.1.1.1.numColors
          (mhvFixedParts q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2).length
          (mhvFreeParts q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2).length
          (mhvAvailColors q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2 q.1.2.1 q.1.2.2).length
          q.2.length
          (mhvRectWeights q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2 q.1.2.1 q.1.2.2))
      encQ encNat :=
    (computableInPolyTime_maxMatchingRect.comp
      ((((computableInPolyTime_numColors.comp hx).prod
        ((ComputableInPolyTime.length_list encUnary).comp hFixed)).prod
        (((ComputableInPolyTime.length_list encUnary).comp hFree).prod
          ((ComputableInPolyTime.length_list encNat).comp havail))).prod
        ((ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.length_list encNat).comp hIp)).prod
          computableInPolyTime_mhvRectWeights))).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.binary_add' hscoreFixed hscoreFree).of_enc_eq fun _ => rfl

end

end Papers.arxiv_1708_03853
