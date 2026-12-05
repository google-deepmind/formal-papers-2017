module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suryajith Chillara, Nutan Limaye, Srikanth
   Srinivasan, "Small-depth Multilinear Formula Lower Bounds for Iterated Matrix Multiplication,
   with Applications", arXiv:1710.05481, https://arxiv.org/abs/1710.05481. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_1710_05481.Basic
public import Papers.arxiv_1710_05481.PartialDerivMatrix
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort

/-!
# Random Restriction Setup and Full-Rank Property for `IMM_d`

This module formalizes the first half of Step 2 of Section 4 (`sec:mainpf`) of Chillara, Limaye,
and Srinivasan (`arXiv:1710.05481`):

* **Algorithm 1 (`alg:sampling`)**: the random restriction sampling distribution `sampleDist d` on
  `(Fin d → Fin 2) × (Fin d → Bool)`, assigning variables in `X` to `Y ∪ Z ∪ {0, 1}`.
* **Observation 16 (`obs:rho`)**: cardinality of `Y` and `Z`, injectivity on non-constant
  variables, support restriction to path edges `(π(i-1), π(i))`, and preservation of multilinearity.
* **Lemma 17, Part 1 (`lem:rand-rest`, `sec:p1`)**: full rank `2 ^ m` of `M_{(Y, Z)}(IMM_d|_ρ)` for
  every sample `ω`.

Parts 2 and 3 of Lemma 17 (together with Claims 18 and 20) are proved in
`Papers.arxiv_1710_05481.RestrictionBounds`.

## Main definitions

* `Papers.arxiv_1710_05481.SampleSpace`, `Papers.arxiv_1710_05481.sampleDist`:
  uniform distribution over `(π, a) ∈ {0, 1}^d × Bool^d` for Algorithm 1.
* `Papers.arxiv_1710_05481.rhoVar`, `Papers.arxiv_1710_05481.rhoPoly`,
  `Papers.arxiv_1710_05481.applyRestriction`, `Papers.arxiv_1710_05481.applyRestrictionFin`:
  the restriction `ρ` and substitution `f ↦ f|_ρ`.
* `Papers.arxiv_1710_05481.YSet`, `Papers.arxiv_1710_05481.ZSet`,
  `Papers.arxiv_1710_05481.mParam`, `Papers.arxiv_1710_05481.mappedVars`:
  the active `Y`, `Z` variable sets and `m = min |Y| |Z|`.

## Main results

* `Papers.arxiv_1710_05481.obs_rho_card`, `Papers.arxiv_1710_05481.obs_rho_inj`,
  `Papers.arxiv_1710_05481.obs_rho_path_only`: **Observation 16 (`obs:rho`)**.
* `Papers.arxiv_1710_05481.rank_partialDerivMatrix_imm2_restriction`:
  **Lemma 17, Part 1 (`lem:rand-rest`)**.
-/

public section

namespace Papers.arxiv_1710_05481

open Function MvPolynomial Cslib.Probability

/-! ### Algorithm 1 (`alg:sampling`) and Observation 16 (`obs:rho`) -/

section SamplingDef

variable {K : Type*}

/-- The flip involution on `Fin 2`, corresponding to `u ↦ ū` in Section 4. -/
@[expose] def flipBit (v : Fin 2) : Fin 2 := 1 - v

/-- `flipBit 0 = 1`. -/
@[simp] theorem flipBit_zero : flipBit 0 = 1 := rfl

/-- `flipBit 1 = 0`. -/
@[simp] theorem flipBit_one : flipBit 1 = 0 := rfl

/-- `flipBit` is an involution. -/
@[simp] theorem flipBit_flipBit (v : Fin 2) : flipBit (flipBit v) = v := by
  fin_cases v <;> rfl

/-- `flipBit v ≠ v`. -/
theorem flipBit_ne (v : Fin 2) : flipBit v ≠ v := by
  fin_cases v <;> decide

/-- `v ≠ flipBit v`. -/
theorem ne_flipBit (v : Fin 2) : v ≠ flipBit v := (flipBit_ne v).symm

/-- Every element of `Fin 2` equals `v` or `flipBit v`. -/
theorem eq_or_eq_flipBit (u v : Fin 2) : u = v ∨ u = flipBit v := by
  fin_cases u <;> fin_cases v <;> decide

/-- The vertex `π(k)` along the path defined by `π : Fin d → Fin 2`, with `π(0) = 0`. -/
@[expose] def pathVertex {d : ℕ} (π : Fin d → Fin 2) : Fin (d + 1) → Fin 2 :=
  Fin.cases 0 π

/-- `pathVertex π 0 = 0`. -/
@[simp] theorem pathVertex_zero {d : ℕ} (π : Fin d → Fin 2) : pathVertex π 0 = 0 := rfl

/-- `pathVertex π (i.succ) = π i`. -/
@[simp] theorem pathVertex_succ {d : ℕ} (π : Fin d → Fin 2) (i : Fin d) :
    pathVertex π i.succ = π i := rfl

/-- Sample space `(π, a) ∈ {0, 1}^d × Bool^d` of Algorithm 1 (`alg:sampling`). -/
abbrev SampleSpace (d : ℕ) := (Fin d → Fin 2) × (Fin d → Bool)

/-- Uniform sampling distribution `S` of Algorithm 1 (`alg:sampling`). -/
@[expose] noncomputable def sampleDist (d : ℕ) : PMF (SampleSpace d) :=
  PMF.uniformOfFintype (SampleSpace d)

/-- Product factorization of `sampleDist d` into independent uniform path and activation draws. -/
theorem sampleDist_eq_bind (d : ℕ) :
    sampleDist d = (PMF.uniformOfFintype (Fin d → Fin 2)).bind fun π =>
      (PMF.uniformOfFintype (Fin d → Bool)).map fun a => (π, a) := by
  rw [sampleDist, PMF.uniformOfFintype_prod]

/-- The set `A = {i : Fin d | a i = true}` of active layers. -/
@[expose] def activeSet {d : ℕ} (a : Fin d → Bool) : Finset (Fin d) :=
  Finset.univ.filter fun i => a i = true

/-- Number of active layers strictly before `i`: the 0-indexed position of `i` in `A`. -/
@[expose] def activeRank {d : ℕ} (a : Fin d → Bool) (i : Fin d) : ℕ :=
  (Finset.univ.filter fun j : Fin d => j < i ∧ a j = true).card

/-- `activeRank a i < d` for every `i : Fin d`. -/
theorem activeRank_lt {d : ℕ} (a : Fin d → Bool) (i : Fin d) : activeRank a i < d := by
  have hnot : i ∉ Finset.univ.filter fun j : Fin d => j < i ∧ a j = true := by simp
  have hlt : activeRank a i < Fintype.card (Fin d) :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h => hnot (h.symm ▸ Finset.mem_univ _)⟩)
  simpa using hlt

/-- For `i ∈ activeSet a`, `activeRank a i < (activeSet a).card`. -/
theorem activeRank_lt_card_activeSet {d : ℕ} (a : Fin d → Bool) {i : Fin d} (hi : a i = true) :
    activeRank a i < (activeSet a).card := by
  have hsub : (Finset.univ.filter fun j : Fin d => j < i ∧ a j = true) ⊂ activeSet a := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro j hj
      simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.2
    · intro h
      have hmem : i ∈ Finset.univ.filter fun j : Fin d => j < i ∧ a j = true := by
        rw [h]; simp [activeSet, hi]
      simp at hmem
  exact Finset.card_lt_card hsub

/-- `activeRank a` is strictly increasing on `activeSet a`. -/
theorem activeRank_strictMono {d : ℕ} (a : Fin d → Bool) {i₁ i₂ : Fin d}
    (h1 : a i₁ = true) (hlt : i₁ < i₂) : activeRank a i₁ < activeRank a i₂ := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨lt_trans hj.1 hlt, hj.2⟩
  · intro h
    have hmem : i₁ ∈ Finset.univ.filter fun j : Fin d => j < i₁ ∧ a j = true := by
      rw [h]; simp [hlt, h1]
    simp at hmem

/-- `activeRank a` maps `activeSet a` onto `{0, ..., (activeSet a).card - 1}`. -/
theorem exists_active_of_rank_lt {d : ℕ} (a : Fin d → Bool) {r : ℕ}
    (hr : r < (activeSet a).card) : ∃ i : Fin d, a i = true ∧ activeRank a i = r := by
  let e : Fin (activeSet a).card ↪o Fin d := (activeSet a).orderEmbOfFin rfl
  let i : Fin d := e ⟨r, hr⟩
  have hi_mem : i ∈ activeSet a := (activeSet a).orderEmbOfFin_mem rfl ⟨r, hr⟩
  have hi : a i = true := (Finset.mem_filter.mp hi_mem).2
  refine ⟨i, hi, ?_⟩
  have heq : (Finset.univ.filter fun j : Fin d => j < i ∧ a j = true) =
      (Finset.univ.filter fun k : Fin (activeSet a).card => k.val < r).image e := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hji, hj⟩
      have hj_mem : j ∈ activeSet a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have hrange : j ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hj_mem
      obtain ⟨k, rfl⟩ := hrange
      have hklt : k < ⟨r, hr⟩ := e.lt_iff_lt.mp hji
      exact ⟨k, hklt, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      have hk_mem : e k ∈ activeSet a := (activeSet a).orderEmbOfFin_mem rfl k
      exact ⟨e.lt_iff_lt.mpr hk, (Finset.mem_filter.mp hk_mem).2⟩
  rw [activeRank, heq, Finset.card_image_of_injective _ e.injective]
  have hcard : (Finset.univ.filter fun k : Fin (activeSet a).card => k.val < r).card = r := by
    let emb : Fin r ↪ Fin (activeSet a).card :=
      ⟨fun x => ⟨x.val, lt_trans x.isLt hr⟩,
        fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hset : (Finset.univ.filter fun k : Fin (activeSet a).card => k.val < r) =
        Finset.univ.image emb := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hk => ⟨⟨k.val, hk⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ => by rw [← hx]; exact x.isLt⟩
    rw [hset, Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]
  exact hcard

/-- The variable in `Y ∪ Z` (encoded as `Fin d ⊕ Fin d`) assigned to `x^{(i)}_{u,v}` by `ρ`, or
`none` if `ρ` sets `x^{(i)}_{u,v}` to a constant in `{0, 1}`. -/
@[expose] def rhoVar {d : ℕ} (ω : SampleSpace d) (x : Fin d × Fin 2 × Fin 2) :
    Option (Fin d ⊕ Fin d) :=
  let (i, u, v) := x
  if ω.2 i = true ∧ u = pathVertex ω.1 i.castSucc ∧ v = pathVertex ω.1 i.succ then
    let r := activeRank ω.2 i
    if r % 2 = 0 then
      some (Sum.inl ⟨r / 2, Nat.lt_of_le_of_lt (Nat.div_le_self _ 2) (activeRank_lt ω.2 i)⟩)
    else
      some (Sum.inr ⟨r / 2, Nat.lt_of_le_of_lt (Nat.div_le_self _ 2) (activeRank_lt ω.2 i)⟩)
  else
    none

/-- The polynomial image `ρ(x^{(i)}_{u,v}) ∈ K[Y ∪ Z]` defined by Algorithm 1 (`alg:sampling`). -/
noncomputable def rhoPoly [CommSemiring K] {d : ℕ} (ω : SampleSpace d)
    (x : Fin d × Fin 2 × Fin 2) : MvPolynomial (Fin d ⊕ Fin d) K :=
  let (i, u, v) := x
  let p0 := pathVertex ω.1 i.castSucc
  let p1 := pathVertex ω.1 i.succ
  if ω.2 i = false then
    if (u = p0 ∧ v = p1) ∨ (u = flipBit p0 ∧ v = flipBit p1) then 1 else 0
  else
    let r := activeRank ω.2 i
    if r % 2 = 0 then
      if u = p0 ∧ v = p1 then
        X (Sum.inl ⟨r / 2, Nat.lt_of_le_of_lt (Nat.div_le_self _ 2) (activeRank_lt ω.2 i)⟩)
      else if u = p0 ∧ v = flipBit p1 then 1 else 0
    else
      if u = p0 ∧ v = p1 then
        X (Sum.inr ⟨r / 2, Nat.lt_of_le_of_lt (Nat.div_le_self _ 2) (activeRank_lt ω.2 i)⟩)
      else if u = flipBit p0 ∧ v = p1 then 1 else 0

/-- Apply restriction `ρ` to a polynomial `f ∈ K[X]`, yielding `f|_ρ ∈ K[Y ∪ Z]`. -/
noncomputable def applyRestriction [CommSemiring K] {d : ℕ} (ω : SampleSpace d) :
    MvPolynomial (Fin d × Fin 2 × Fin 2) K →ₐ[K] MvPolynomial (Fin d ⊕ Fin d) K :=
  aeval (rhoPoly ω)

/-- Apply restriction `ρ` to a polynomial in `Fin (4 * d)` variables (via `imm2VarEquiv d`). -/
noncomputable def applyRestrictionFin [CommSemiring K] {d : ℕ} (ω : SampleSpace d)
    (f : MvPolynomial (Fin (4 * d)) K) : MvPolynomial (Fin d ⊕ Fin d) K :=
  applyRestriction ω (rename (imm2VarEquiv d) f)

/-- The active `Y`-variable set `Y = Ỹ ∩ Img(ρ)`. -/
def YSet {d : ℕ} (ω : SampleSpace d) : Finset (Fin d ⊕ Fin d) :=
  (Finset.univ.filter fun r : Fin d => r.val < ((activeSet ω.2).card + 1) / 2).image Sum.inl

/-- The active `Z`-variable set `Z = Z̃ ∩ Img(ρ)`. -/
def ZSet {d : ℕ} (ω : SampleSpace d) : Finset (Fin d ⊕ Fin d) :=
  (Finset.univ.filter fun r : Fin d => r.val < (activeSet ω.2).card / 2).image Sum.inr

/-- The rank parameter `m(ρ) = min(|Y|, |Z|) = |Z| = ⌊|A| / 2⌋`. -/
@[expose] def mParam {d : ℕ} (ω : SampleSpace d) : ℕ :=
  (activeSet ω.2).card / 2

/-- Set of `Y ∪ Z` variables arising from a subset `S ⊆ X` under restriction `ρ`. -/
@[expose] def mappedVars {d : ℕ} (ω : SampleSpace d) (S : Finset (Fin d × Fin 2 × Fin 2)) :
    Finset (Fin d ⊕ Fin d) :=
  S.biUnion fun x => (rhoVar ω x).toFinset

/-- Membership characterization of `mappedVars ω S`. -/
theorem mem_mappedVars_iff {d : ℕ} (ω : SampleSpace d)
    (S : Finset (Fin d × Fin 2 × Fin 2)) (w : Fin d ⊕ Fin d) :
    w ∈ mappedVars ω S ↔ ∃ x ∈ S, rhoVar ω x = some w := by
  simp [mappedVars]

/-- `YSet ω` and `ZSet ω` are disjoint. -/
theorem disjoint_YSet_ZSet {d : ℕ} (ω : SampleSpace d) : Disjoint (YSet ω) (ZSet ω) := by
  rw [Finset.disjoint_left]
  intro w hY hZ
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hY
  obtain ⟨_, _, h⟩ := Finset.mem_image.mp hZ
  cases h

/-- **Observation 16, item 1 (`obs:rho`)**: `|Y| = ⌈|A|/2⌉`, `|Z| = ⌊|A|/2⌋`, `|Z| ≤ |Y| ≤ |Z| + 1`,
and `min |Y| |Z| = m(ρ)`. -/
theorem obs_rho_card {d : ℕ} (ω : SampleSpace d) :
    (YSet ω).card = ((activeSet ω.2).card + 1) / 2 ∧
    (ZSet ω).card = (activeSet ω.2).card / 2 ∧
    (ZSet ω).card ≤ (YSet ω).card ∧
    (YSet ω).card ≤ (ZSet ω).card + 1 ∧
    min (YSet ω).card (ZSet ω).card = mParam ω := by
  have hle_d : (activeSet ω.2).card ≤ d :=
    (Finset.card_le_univ _).trans (by simp)
  have hcard_lt : ∀ k ≤ d, (Finset.univ.filter fun r : Fin d => r.val < k).card = k := by
    intro k hk
    let emb : Fin k ↪ Fin d :=
      ⟨fun x => ⟨x.val, lt_of_lt_of_le x.isLt hk⟩,
        fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hset : (Finset.univ.filter fun r : Fin d => r.val < k) = Finset.univ.image emb := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hr => ⟨⟨r.val, hr⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ => by rw [← hx]; exact x.isLt⟩
    rw [hset, Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]
  have hY : (YSet ω).card = ((activeSet ω.2).card + 1) / 2 := by
    rw [YSet, Finset.card_image_of_injective _ Sum.inl_injective]
    exact hcard_lt _ (by omega)
  have hZ : (ZSet ω).card = (activeSet ω.2).card / 2 := by
    rw [ZSet, Finset.card_image_of_injective _ Sum.inr_injective]
    exact hcard_lt _ (by omega)
  refine ⟨hY, hZ, by omega, by omega, ?_⟩
  rw [min_eq_right (by omega), hZ, mParam]

/-- **Observation 16, item 2 (`obs:rho`)**: distinct variables in `X` cannot be mapped to the same
variable in `Y ∪ Z`. -/
theorem obs_rho_inj {d : ℕ} (ω : SampleSpace d) {x₁ x₂ : Fin d × Fin 2 × Fin 2}
    {w : Fin d ⊕ Fin d} (h1 : rhoVar ω x₁ = some w) (h2 : rhoVar ω x₂ = some w) : x₁ = x₂ := by
  rcases x₁ with ⟨i₁, u₁, v₁⟩
  rcases x₂ with ⟨i₂, u₂, v₂⟩
  have h12 : rhoVar ω (i₁, u₁, v₁) = rhoVar ω (i₂, u₂, v₂) := h1.trans h2.symm
  dsimp only [rhoVar] at h1 h2 h12
  by_cases hc1 : ω.2 i₁ = true ∧ u₁ = pathVertex ω.1 i₁.castSucc ∧ v₁ = pathVertex ω.1 i₁.succ
  · by_cases hc2 : ω.2 i₂ = true ∧ u₂ = pathVertex ω.1 i₂.castSucc ∧ v₂ = pathVertex ω.1 i₂.succ
    · simp only [hc1, hc2] at h1 h2 h12
      by_cases hp1 : activeRank ω.2 i₁ % 2 = 0 <;> by_cases hp2 : activeRank ω.2 i₂ % 2 = 0
      · simp only [hp1, hp2, ↓reduceIte] at h12
        have hval : activeRank ω.2 i₁ / 2 = activeRank ω.2 i₂ / 2 :=
          congrArg Fin.val (Sum.inl_injective (Option.some.inj h12))
        have hreq : activeRank ω.2 i₁ = activeRank ω.2 i₂ := by omega
        have hi : i₁ = i₂ := by
          rcases lt_trichotomy i₁ i₂ with hlt | heq' | hgt
          · exact absurd hreq (ne_of_lt (activeRank_strictMono ω.2 hc1.1 hlt))
          · exact heq'
          · exact absurd hreq.symm (ne_of_lt (activeRank_strictMono ω.2 hc2.1 hgt))
        subst hi
        exact Prod.ext rfl (Prod.ext (hc1.2.1.trans hc2.2.1.symm) (hc1.2.2.trans hc2.2.2.symm))
      · simp only [hp1, hp2, ↓reduceIte] at h12
        cases Option.some.inj h12
      · simp only [hp1, hp2, ↓reduceIte] at h12
        cases Option.some.inj h12
      · simp only [hp1, hp2, ↓reduceIte] at h12
        have hval : activeRank ω.2 i₁ / 2 = activeRank ω.2 i₂ / 2 :=
          congrArg Fin.val (Sum.inr_injective (Option.some.inj h12))
        have hreq : activeRank ω.2 i₁ = activeRank ω.2 i₂ := by omega
        have hi : i₁ = i₂ := by
          rcases lt_trichotomy i₁ i₂ with hlt | heq' | hgt
          · exact absurd hreq (ne_of_lt (activeRank_strictMono ω.2 hc1.1 hlt))
          · exact heq'
          · exact absurd hreq.symm (ne_of_lt (activeRank_strictMono ω.2 hc2.1 hgt))
        subst hi
        exact Prod.ext rfl (Prod.ext (hc1.2.1.trans hc2.2.1.symm) (hc1.2.2.trans hc2.2.2.symm))
    · simp only [hc2, ↓reduceIte] at h2; cases h2
  · simp only [hc1, ↓reduceIte] at h1; cases h1

/-- **Observation 16, item 3 (`obs:rho`)**: `rhoVar ω x` is `some w` iff `x` lies on the path `π`
at an active layer `a i = true`; in that case `rhoPoly ω x = X w`, and otherwise `rhoPoly ω x` is
a constant `0` or `1`. -/
theorem obs_rho_path_only [CommSemiring K] {d : ℕ} (ω : SampleSpace d)
    (x : Fin d × Fin 2 × Fin 2) :
    ((rhoVar ω x).isSome ↔
      ω.2 x.1 = true ∧ x.2.1 = pathVertex ω.1 x.1.castSucc ∧ x.2.2 = pathVertex ω.1 x.1.succ) ∧
    (∀ w, rhoVar ω x = some w → rhoPoly (K := K) ω x = X w) ∧
    (rhoVar ω x = none → rhoPoly (K := K) ω x = 0 ∨ rhoPoly (K := K) ω x = 1) := by
  rcases x with ⟨i, u, v⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [rhoVar]
    split_ifs <;> simp_all
  · intro w hw
    dsimp only [rhoVar] at hw
    dsimp only [rhoPoly]
    by_cases hc : ω.2 i = true ∧ u = pathVertex ω.1 i.castSucc ∧ v = pathVertex ω.1 i.succ
    · simp only [hc] at hw
      have haf : ω.2 i ≠ false := by rw [hc.1]; decide
      by_cases hp : activeRank ω.2 i % 2 = 0
      · simp only [hp, ↓reduceIte] at hw
        cases hw
        simp [haf, hp, hc.2.1, hc.2.2]
      · simp only [hp, ↓reduceIte] at hw
        cases hw
        simp [haf, hp, hc.2.1, hc.2.2]
    · simp only [hc] at hw
      cases hw
  · intro hn
    dsimp only [rhoVar] at hn
    dsimp only [rhoPoly]
    by_cases hc : ω.2 i = true ∧ u = pathVertex ω.1 i.castSucc ∧ v = pathVertex ω.1 i.succ
    · by_cases hp : activeRank ω.2 i % 2 = 0 <;> simp [hc, hp] at hn
    · by_cases haf : ω.2 i = false
      · simp only [haf, ↓reduceIte]; split_ifs <;> simp
      · have hat : ω.2 i = true := by cases h : ω.2 i <;> simp_all
        have hnotuv : ¬ (u = pathVertex ω.1 i.castSucc ∧ v = pathVertex ω.1 i.succ) := fun h =>
          hc ⟨hat, h.1, h.2⟩
        simp only [haf]
        split_ifs <;> simp_all

/-- Every variable in `rhoVar ω x` lies in `YSet ω ∪ ZSet ω`. -/
theorem rhoVar_mem_YSet_union_ZSet {d : ℕ} (ω : SampleSpace d) {x : Fin d × Fin 2 × Fin 2}
    {w : Fin d ⊕ Fin d} (hw : rhoVar ω x = some w) : w ∈ YSet ω ∪ ZSet ω := by
  rcases x with ⟨i, u, v⟩
  dsimp only [rhoVar] at hw
  by_cases hc : ω.2 i = true ∧ u = pathVertex ω.1 i.castSucc ∧ v = pathVertex ω.1 i.succ
  · simp only [hc] at hw
    by_cases hp : activeRank ω.2 i % 2 = 0
    · simp only [hp, ↓reduceIte] at hw
      cases hw
      refine Finset.mem_union_left _ ?_
      simp only [YSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt := activeRank_lt_card_activeSet ω.2 hc.1
      exact ⟨⟨activeRank ω.2 i / 2, Nat.lt_of_le_of_lt (Nat.div_le_self _ 2) (activeRank_lt ω.2 i)⟩,
        by dsimp only; omega, rfl⟩
    · simp only [hp, ↓reduceIte] at hw
      cases hw
      refine Finset.mem_union_right _ ?_
      simp only [ZSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt := activeRank_lt_card_activeSet ω.2 hc.1
      exact ⟨⟨activeRank ω.2 i / 2, Nat.lt_of_le_of_lt (Nat.div_le_self _ 2) (activeRank_lt ω.2 i)⟩,
        by dsimp only; omega, rfl⟩
  · simp only [hc, ↓reduceIte] at hw
    cases hw

/-- The image of all variables `Finset.univ` under `rhoVar ω` is exactly `YSet ω ∪ ZSet ω`. -/
theorem mappedVars_univ {d : ℕ} (ω : SampleSpace d) :
    mappedVars ω Finset.univ = YSet ω ∪ ZSet ω := by
  ext w
  simp only [mappedVars, Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset]
  constructor
  · rintro ⟨x, hx⟩
    exact rhoVar_mem_YSet_union_ZSet ω hx
  · intro hw
    rcases Finset.mem_union.mp hw with hY | hZ
    · simp only [YSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hY
      obtain ⟨r, hr, rfl⟩ := hY
      have h2r : 2 * r.val < (activeSet ω.2).card := by omega
      obtain ⟨i, hi, hrank⟩ := exists_active_of_rank_lt ω.2 h2r
      refine ⟨(i, pathVertex ω.1 i.castSucc, pathVertex ω.1 i.succ), ?_⟩
      dsimp only [rhoVar]
      have hcond : ω.2 i = true ∧ pathVertex ω.1 i.castSucc = pathVertex ω.1 i.castSucc ∧
          pathVertex ω.1 i.succ = pathVertex ω.1 i.succ := ⟨hi, rfl, rfl⟩
      have heven : activeRank ω.2 i % 2 = 0 := by omega
      simp only [hcond, and_self, ↓reduceIte, heven]
      congr 2; ext; dsimp only; omega
    · simp only [ZSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hZ
      obtain ⟨r, hr, rfl⟩ := hZ
      have h2r : 2 * r.val + 1 < (activeSet ω.2).card := by omega
      obtain ⟨i, hi, hrank⟩ := exists_active_of_rank_lt ω.2 h2r
      refine ⟨(i, pathVertex ω.1 i.castSucc, pathVertex ω.1 i.succ), ?_⟩
      dsimp only [rhoVar]
      have hcond : ω.2 i = true ∧ pathVertex ω.1 i.castSucc = pathVertex ω.1 i.castSucc ∧
          pathVertex ω.1 i.succ = pathVertex ω.1 i.succ := ⟨hi, rfl, rfl⟩
      have hodd : ¬ activeRank ω.2 i % 2 = 0 := by omega
      simp only [hcond, and_self, ↓reduceIte, hodd]
      congr 2; ext; dsimp only; omega

/-- Disjoint subsets of `X` map to disjoint subsets of `Y ∪ Z` under `mappedVars ω`. -/
theorem disjoint_mappedVars {d : ℕ} (ω : SampleSpace d)
    {S₁ S₂ : Finset (Fin d × Fin 2 × Fin 2)} (h : Disjoint S₁ S₂) :
    Disjoint (mappedVars ω S₁) (mappedVars ω S₂) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  simp only [mappedVars, Finset.mem_biUnion, Option.mem_toFinset] at h1 h2
  obtain ⟨x₁, hx₁, hw₁⟩ := h1
  obtain ⟨x₂, hx₂, hw₂⟩ := h2
  have heq := obs_rho_inj ω hw₁ hw₂
  subst heq
  exact Finset.disjoint_left.mp h hx₁ hx₂

/-- `mappedVars ω` distributes over `biUnion`. -/
theorem mappedVars_biUnion {d : ℕ} {ι : Type*} (ω : SampleSpace d) (s : Finset ι)
    (X : ι → Finset (Fin d × Fin 2 × Fin 2)) :
    mappedVars ω (s.biUnion X) = s.biUnion (fun i => mappedVars ω (X i)) := by
  ext w
  simp only [mappedVars, Finset.mem_biUnion]
  exact ⟨fun ⟨x, ⟨i, hi, hx⟩, hw⟩ => ⟨i, hi, x, hx, hw⟩,
    fun ⟨i, hi, x, hx, hw⟩ => ⟨x, ⟨i, hi, hx⟩, hw⟩⟩

/-- `mappedVars ω` distributes over union. -/
theorem mappedVars_union {d : ℕ} (ω : SampleSpace d)
    (S₁ S₂ : Finset (Fin d × Fin 2 × Fin 2)) :
    mappedVars ω (S₁ ∪ S₂) = mappedVars ω S₁ ∪ mappedVars ω S₂ := by
  ext w
  simp only [mappedVars, Finset.mem_biUnion, Finset.mem_union]
  exact ⟨fun ⟨x, hx, hw⟩ => hx.elim (fun h => Or.inl ⟨x, h, hw⟩) (fun h => Or.inr ⟨x, h, hw⟩),
    fun h => h.elim (fun ⟨x, hx, hw⟩ => ⟨x, Or.inl hx, hw⟩)
      (fun ⟨x, hx, hw⟩ => ⟨x, Or.inr hx, hw⟩)⟩

private theorem applyRestriction_C [CommSemiring K] {d : ℕ} (ω : SampleSpace d) (c : K) :
    applyRestriction ω (C c) = C c := by
  rw [applyRestriction, aeval_C, algebraMap_eq]

private theorem applyRestriction_X [CommSemiring K] {d : ℕ} (ω : SampleSpace d)
    (x : Fin d × Fin 2 × Fin 2) :
    applyRestriction (K := K) ω (X x) = rhoPoly ω x := by
  rw [applyRestriction, aeval_X]

/-- Every variable appearing in `applyRestriction ω f` lies in `mappedVars ω f.vars`. -/
theorem vars_applyRestriction_subset [CommSemiring K] {d : ℕ} (ω : SampleSpace d)
    (f : MvPolynomial (Fin d × Fin 2 × Fin 2) K) :
    (applyRestriction ω f).vars ⊆ mappedVars ω f.vars := by
  classical
  have hrepr : f = ∑ m ∈ f.support, C (f.coeff m) * ∏ x ∈ m.support, X x ^ m x := by
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [monomial_eq, Finsupp.prod]
  conv_lhs => rw [hrepr]
  rw [map_sum]
  refine (vars_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun m hm => ?_)
  rw [map_mul, applyRestriction_C, map_prod]
  refine (vars_mul _ _).trans (Finset.union_subset (by simp) ?_)
  refine (vars_prod _).trans (Finset.biUnion_subset.mpr fun x hx => ?_)
  rw [map_pow]
  refine (vars_pow _ _).trans ?_
  have hx_vars : x ∈ f.vars :=
    mem_vars_of_mem_support_apply_ne_zero hm (Finsupp.mem_support_iff.mp hx)
  refine (?_ : (applyRestriction ω (X x)).vars ⊆ (rhoVar ω x).toFinset).trans
    (Finset.subset_biUnion_of_mem (fun y => (rhoVar ω y).toFinset) hx_vars)
  rw [applyRestriction_X]
  cases h : rhoVar ω x with
  | none =>
    rcases (obs_rho_path_only (K := K) ω x).2.2 h with h0 | h1'
    · simp [h0]
    · simp [h1']
  | some w =>
    rw [(obs_rho_path_only (K := K) ω x).2.1 w h]
    exact (vars_X_subset_singleton w).trans (by simp)

/-- `applyRestriction ω` preserves `IsMultilinear`. -/
theorem IsMultilinear.applyRestriction [CommSemiring K] {d : ℕ} (ω : SampleSpace d)
    {f : MvPolynomial (Fin d × Fin 2 × Fin 2) K} (hf : IsMultilinear f) :
    IsMultilinear (applyRestriction ω f) := by
  classical
  have hrepr : f = ∑ m ∈ f.support, C (f.coeff m) * ∏ x ∈ m.support, X x ^ m x := by
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [monomial_eq, Finsupp.prod]
  rw [hrepr, map_sum]
  refine IsMultilinear.sum f.support fun m hm => ?_
  rw [map_mul, applyRestriction_C, map_prod]
  refine (?_ : IsMultilinear _).C_mul (f.coeff m)
  have hpow : ∏ x ∈ m.support,
        Papers.arxiv_1710_05481.applyRestriction (K := K) ω (X x ^ m x) =
      ∏ x ∈ m.support, rhoPoly ω x := by
    refine Finset.prod_congr rfl fun x hx => ?_
    have hle1 : m x ≤ 1 :=
      (Finset.le_sup (f := fun d : (Fin d × Fin 2 × Fin 2) →₀ ℕ => d x) hm).trans
        (by rw [← degreeOf_eq_sup]; exact (isMultilinear_iff_degreeOf_le_one f).mp hf x)
    have hpos : 0 < m x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
    have h1 : m x = 1 := by omega
    rw [h1, pow_one, applyRestriction_X]
  rw [hpow]
  refine IsMultilinear.prod_of_pairwise_disjoint_vars m.support (fun x _ => ?_) ?_
  · cases h : rhoVar ω x with
    | none =>
      rcases (obs_rho_path_only (K := K) ω x).2.2 h with h0 | h1'
      · rw [h0]; exact isMultilinear_zero
      · rw [h1']; exact isMultilinear_C 1
    | some w =>
      rw [(obs_rho_path_only (K := K) ω x).2.1 w h]
      exact isMultilinear_X w
  · intro x₁ _ x₂ _ hne
    have hv : ∀ x, (rhoPoly (K := K) ω x).vars ⊆ (rhoVar ω x).toFinset := fun x => by
      cases h : rhoVar ω x with
      | none =>
        rcases (obs_rho_path_only (K := K) ω x).2.2 h with h0 | h1'
        · simp [h0]
        · simp [h1']
      | some w =>
        rw [(obs_rho_path_only (K := K) ω x).2.1 w h]
        exact (vars_X_subset_singleton w).trans (by simp)
    refine Disjoint.mono (hv x₁) (hv x₂) ?_
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact hne (obs_rho_inj ω (Option.mem_toFinset.mp hw1) (Option.mem_toFinset.mp hw2))

/-- `applyRestriction ω` preserves `totalDegree ≤ 1`. -/
theorem totalDegree_applyRestriction_le_one [CommSemiring K] {d : ℕ} (ω : SampleSpace d)
    {f : MvPolynomial (Fin d × Fin 2 × Fin 2) K} (hf : f.totalDegree ≤ 1) :
    (applyRestriction ω f).totalDegree ≤ 1 := by
  classical
  have hrepr : f = ∑ m ∈ f.support, C (f.coeff m) * ∏ x ∈ m.support, X x ^ m x := by
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [monomial_eq, Finsupp.prod]
  rw [hrepr, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [map_mul, applyRestriction_C]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, map_prod]
  have hsum_le : m.sum (fun _ k => k) ≤ 1 := (Finset.le_sup hm).trans hf
  have hcard : m.support.card ≤ 1 := by
    have h1 : m.support.card ≤ m.sum (fun _ k => k) := by
      rw [Finsupp.sum]
      calc m.support.card = ∑ _ ∈ m.support, 1 := by simp
        _ ≤ ∑ x ∈ m.support, m x := Finset.sum_le_sum fun x hx =>
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
    omega
  by_cases hempty : m.support = ∅
  · simp [hempty]
  · obtain ⟨x, hmem⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hsupp : m.support = {x} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hmem, fun y hy => Finset.card_le_one.mp hcard y hy x hmem⟩
    have hmx : m x = 1 := by
      have hpos : 0 < m x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
      rw [Finsupp.sum, hsupp, Finset.sum_singleton] at hsum_le
      omega
    rw [hsupp, Finset.prod_singleton, hmx, pow_one, applyRestriction_X]
    cases h : rhoVar ω x with
    | none =>
      rcases (obs_rho_path_only (K := K) ω x).2.2 h with h0 | h1'
      · simp [h0]
      · simp [h1']
    | some w =>
      rw [(obs_rho_path_only (K := K) ω x).2.1 w h]
      by_cases hnt : Nontrivial K
      · exact le_of_eq (totalDegree_X w)
      · rw [not_nontrivial_iff_subsingleton] at hnt
        simp [Subsingleton.elim (X w : MvPolynomial (Fin d ⊕ Fin d) K) 0]

end SamplingDef

/-! ### Lemma 17, Part 1 (`sec:p1`): `IMM_d|_ρ` has full rank `2 ^ m` -/

section Part1FullRank

variable {K : Type*}

/-- Prefix count of active layers strictly before `k` (`k ≤ d`). -/
private def prefixActiveCount {d : ℕ} (a : Fin d → Bool) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin d => i.val < k ∧ a i = true).card

private theorem prefixActiveCount_zero {d : ℕ} (a : Fin d → Bool) :
    prefixActiveCount a 0 = 0 := by
  simp [prefixActiveCount]

private theorem prefixActiveCount_full {d : ℕ} (a : Fin d → Bool) :
    prefixActiveCount a d = (activeSet a).card := by
  simp only [prefixActiveCount, activeSet]
  congr 1; ext i; simp

private theorem prefixActiveCount_eq_activeRank {d : ℕ} (a : Fin d → Bool) (i : Fin d) :
    prefixActiveCount a i.val = activeRank a i := by
  rfl

private theorem prefixActiveCount_succ {d : ℕ} (a : Fin d → Bool) (k : ℕ) (hk : k < d) :
    prefixActiveCount a (k + 1) =
      prefixActiveCount a k + if a ⟨k, hk⟩ = true then 1 else 0 := by
  let S := Finset.univ.filter fun i : Fin d => i.val < k ∧ a i = true
  let S' := Finset.univ.filter fun i : Fin d => i.val < k + 1 ∧ a i = true
  have hnot : (⟨k, hk⟩ : Fin d) ∉ S := by simp [S]
  by_cases ha : a ⟨k, hk⟩ = true
  · have hEq : S' = insert ⟨k, hk⟩ S := by
      ext i; simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      constructor
      · rintro ⟨hlt, hai⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inr ⟨h, hai⟩
        · exact Or.inl h
      · rintro (rfl | ⟨h, hai⟩)
        · exact ⟨Nat.lt_succ_self _, ha⟩
        · exact ⟨Nat.lt_succ_of_lt h, hai⟩
    simp only [prefixActiveCount, ha, ↓reduceIte]
    change S'.card = S.card + 1
    rw [hEq, Finset.card_insert_of_notMem hnot]
  · have hEq : S' = S := by
      ext i; simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hai⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact ⟨h, hai⟩
        · exfalso; exact ha (by have : i = ⟨k, hk⟩ := Fin.ext h; rwa [← this])
      · rintro ⟨h, hai⟩; exact ⟨Nat.lt_succ_of_lt h, hai⟩
    simp only [prefixActiveCount, ha]
    change S'.card = S.card + 0
    rw [hEq, add_zero]

/-- Product `∏_{r < q} (1 + y_r z_r)` over `Fin d ⊕ Fin d`. -/
private noncomputable def pairProd [CommSemiring K] (d q : ℕ) (hq : q ≤ d) :
    MvPolynomial (Fin d ⊕ Fin d) K :=
  ∏ r : Fin q,
    (1 + X (Sum.inl ⟨r.val, lt_of_lt_of_le r.isLt hq⟩) *
      X (Sum.inr ⟨r.val, lt_of_lt_of_le r.isLt hq⟩))

private theorem pairProd_congr [CommSemiring K] {d q₁ q₂ : ℕ} (h : q₁ = q₂)
    (h₁ : q₁ ≤ d) (h₂ : q₂ ≤ d) :
    pairProd (K := K) d q₁ h₁ = pairProd d q₂ h₂ := by
  subst h; rfl

/-- Prefix matrix product of the first `k` restricted `2 × 2` matrices (`k ≤ d`). -/
private noncomputable def restrictedPrefixProd [CommSemiring K] {d : ℕ} (ω : SampleSpace d) :
    (k : ℕ) → k ≤ d → Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin d ⊕ Fin d) K)
  | 0, _ => 1
  | k + 1, hk =>
      restrictedPrefixProd ω k (Nat.le_of_succ_le hk) *
        Matrix.of (fun u v => rhoPoly ω (⟨k, hk⟩, u, v))

private theorem restrictedPrefixProd_full [CommSemiring K] {d : ℕ} (ω : SampleSpace d) :
    restrictedPrefixProd (K := K) ω d le_rfl =
      (imm2MatProd K d).map (applyRestriction ω) := by
  have hgen : ∀ k (hk : k ≤ d),
      restrictedPrefixProd (K := K) ω k hk =
        ((List.ofFn fun i : Fin k =>
          imm2Matrix K d ⟨i.val, lt_of_lt_of_le i.isLt hk⟩).prod).map (applyRestriction ω) := by
    intro k
    induction k with
    | zero =>
      intro _; simp [restrictedPrefixProd]
    | succ k ih =>
      intro hk
      rw [restrictedPrefixProd, ih (Nat.le_of_succ_le hk), List.ofFn_succ', List.prod_concat,
        Matrix.map_mul]
      congr 1
      ext u v
      simp only [Matrix.map_apply, Matrix.of_apply, imm2Matrix_apply, applyRestriction, aeval_X,
        Fin.val_last]
  rw [hgen d le_rfl, imm2MatProd_eq_listProd]

/-- Inductive invariant tracking row `0` of `restrictedPrefixProd ω k hk`. -/
private theorem restrictedPrefixProd_row0 [CommSemiring K] {d : ℕ} (ω : SampleSpace d) :
    ∀ (k : ℕ) (hk : k ≤ d),
      let c := prefixActiveCount ω.2 k
      let q := c / 2
      have hq : q ≤ d := Nat.le_trans (Nat.div_le_self _ 2)
        ((Finset.card_le_univ _).trans (by simp))
      let p := pathVertex ω.1 ⟨k, Nat.lt_succ_of_le hk⟩
      (c % 2 = 0 →
        restrictedPrefixProd (K := K) ω k hk 0 p = pairProd d q hq ∧
        restrictedPrefixProd (K := K) ω k hk 0 (flipBit p) = 0) ∧
      (c % 2 ≠ 0 →
        ∃ hqlt : q < d,
          restrictedPrefixProd (K := K) ω k hk 0 p =
            X (Sum.inl ⟨q, hqlt⟩) * pairProd d q hq ∧
          restrictedPrefixProd (K := K) ω k hk 0 (flipBit p) = pairProd d q hq) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨fun _ => ?_, fun h => absurd (by simp [prefixActiveCount_zero]) h⟩
    have hp0 : pathVertex ω.1 ⟨0, Nat.lt_succ_of_le hk⟩ = 0 := rfl
    have hq0 : prefixActiveCount ω.2 0 / 2 = 0 := by simp [prefixActiveCount_zero]
    rw [hp0, pairProd_congr hq0 _ (Nat.zero_le d)]
    simp [restrictedPrefixProd, pairProd, Matrix.one_apply, flipBit_zero]
  | succ k ih =>
    intro hk
    have hk_le : k ≤ d := Nat.le_of_succ_le hk
    have ihk := ih hk_le
    dsimp only at ihk ⊢
    let p0 := pathVertex ω.1 ⟨k, Nat.lt_succ_of_le hk_le⟩
    let p1 := pathVertex ω.1 ⟨k + 1, Nat.lt_succ_of_le hk⟩
    have hq_le : prefixActiveCount ω.2 k / 2 ≤ d :=
      Nat.le_trans (Nat.div_le_self _ 2) ((Finset.card_le_univ _).trans (by simp))
    have hmul_entry : ∀ w : Fin 2,
        restrictedPrefixProd (K := K) ω (k + 1) hk 0 w =
          restrictedPrefixProd (K := K) ω k hk_le 0 p0 * rhoPoly ω (⟨k, hk⟩, p0, w) +
          restrictedPrefixProd (K := K) ω k hk_le 0 (flipBit p0) *
            rhoPoly ω (⟨k, hk⟩, flipBit p0, w) := by
      intro w
      rw [restrictedPrefixProd, Matrix.mul_apply, Fin.sum_univ_two]
      change restrictedPrefixProd (K := K) ω k hk_le 0 0 * rhoPoly ω (⟨k, hk⟩, 0, w) +
          restrictedPrefixProd (K := K) ω k hk_le 0 1 * rhoPoly ω (⟨k, hk⟩, 1, w) = _
      generalize p0 = b
      fin_cases b
      · rfl
      · exact add_comm _ _
    have hrank_eq : activeRank ω.2 ⟨k, hk⟩ = prefixActiveCount ω.2 k :=
      (prefixActiveCount_eq_activeRank ω.2 ⟨k, hk⟩).symm
    have hc_succ := prefixActiveCount_succ ω.2 k hk
    have hp0_c : pathVertex ω.1 (⟨k, hk⟩ : Fin d).castSucc = p0 := rfl
    have hp1_c : pathVertex ω.1 (⟨k, hk⟩ : Fin d).succ = p1 := rfl
    cases ha : ω.2 ⟨k, hk⟩ with
    | false =>
      have hc1 : prefixActiveCount ω.2 (k + 1) = prefixActiveCount ω.2 k := by
        simpa [ha] using hc_succ
      have hM00 : rhoPoly (K := K) ω (⟨k, hk⟩, p0, p1) = 1 := by
        dsimp only [rhoPoly]; rw [hp0_c, hp1_c]; simp [ha]
      have hM01 : rhoPoly (K := K) ω (⟨k, hk⟩, p0, flipBit p1) = 0 := by
        dsimp only [rhoPoly]; rw [hp0_c, hp1_c]; simp [ha, flipBit_ne, ne_flipBit]
      have hM10 : rhoPoly (K := K) ω (⟨k, hk⟩, flipBit p0, p1) = 0 := by
        dsimp only [rhoPoly]; rw [hp0_c, hp1_c]; simp [ha, flipBit_ne, ne_flipBit]
      have hM11 : rhoPoly (K := K) ω (⟨k, hk⟩, flipBit p0, flipBit p1) = 1 := by
        dsimp only [rhoPoly]; rw [hp0_c, hp1_c]; simp [ha]
      refine ⟨fun heven1 => ?_, fun hodd1 => ?_⟩
      · have heven : prefixActiveCount ω.2 k % 2 = 0 := by rwa [hc1] at heven1
        obtain ⟨h1, h2⟩ := ihk.1 heven
        rw [pairProd_congr (congrArg (· / 2) hc1) _ hq_le]
        rw [hmul_entry p1, hmul_entry (flipBit p1), hM00, hM01, hM10, hM11]
        exact ⟨by simp [p0, h1], by simp [p0, h2]⟩
      · have hodd : prefixActiveCount ω.2 k % 2 ≠ 0 := by rwa [hc1] at hodd1
        obtain ⟨hqlt, h1, h2⟩ := ihk.2 hodd
        refine ⟨by rw [hc1]; exact hqlt, ?_, ?_⟩
        · rw [pairProd_congr (congrArg (· / 2) hc1) _ hq_le, hmul_entry p1, hM00, hM10,
            mul_one, mul_zero, add_zero]
          change restrictedPrefixProd (K := K) ω k hk_le 0 (pathVertex ω.1 ⟨k, _⟩) = _
          rw [h1]
          congr 3; ext; exact congrArg (· / 2) hc1.symm
        · rw [pairProd_congr (congrArg (· / 2) hc1) _ hq_le, hmul_entry (flipBit p1), hM01, hM11,
            mul_zero, zero_add, mul_one]
          exact h2
    | true =>
      have hc1 : prefixActiveCount ω.2 (k + 1) = prefixActiveCount ω.2 k + 1 := by
        simpa [ha] using hc_succ
      have hqlt : prefixActiveCount ω.2 k / 2 < d :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ 2)
          (by rw [← hrank_eq]; exact activeRank_lt ω.2 ⟨k, hk⟩)
      refine ⟨fun heven' => ?_, fun hodd => ?_⟩
      · have hodd_prev : prefixActiveCount ω.2 k % 2 ≠ 0 := by omega
        obtain ⟨hqlt', h1, h2⟩ := ihk.2 hodd_prev
        have hq_eq : prefixActiveCount ω.2 (k + 1) / 2 = prefixActiveCount ω.2 k / 2 + 1 := by omega
        have hM00 : rhoPoly (K := K) ω (⟨k, hk⟩, p0, p1) =
            X (Sum.inr ⟨prefixActiveCount ω.2 k / 2, hqlt'⟩) := by
          dsimp only [rhoPoly]; rw [hp0_c, hp1_c]
          simp only [ha, Bool.true_eq_false, ↓reduceIte, hrank_eq, hodd_prev, and_self]
        have hM10 : rhoPoly (K := K) ω (⟨k, hk⟩, flipBit p0, p1) = 1 := by
          dsimp only [rhoPoly]; rw [hp0_c, hp1_c]
          simp only [ha, Bool.true_eq_false, ↓reduceIte, hrank_eq, hodd_prev,
            flipBit_ne, false_and, and_self]
        have hM01 : rhoPoly (K := K) ω (⟨k, hk⟩, p0, flipBit p1) = 0 := by
          dsimp only [rhoPoly]; rw [hp0_c, hp1_c]
          simp only [ha, Bool.true_eq_false, ↓reduceIte, hrank_eq, hodd_prev, flipBit_ne, and_false]
        have hM11 : rhoPoly (K := K) ω (⟨k, hk⟩, flipBit p0, flipBit p1) = 0 := by
          dsimp only [rhoPoly]; rw [hp0_c, hp1_c]
          simp only [ha, Bool.true_eq_false, ↓reduceIte, hrank_eq, hodd_prev, flipBit_ne, and_false]
        refine ⟨?_, ?_⟩
        · rw [hmul_entry p1, hM00, hM10, mul_one]
          change restrictedPrefixProd (K := K) ω k hk_le 0 (pathVertex ω.1 ⟨k, _⟩) * _ +
              restrictedPrefixProd (K := K) ω k hk_le 0 (flipBit (pathVertex ω.1 ⟨k, _⟩)) = _
          rw [h1, h2]
          have hq1 : prefixActiveCount ω.2 k / 2 + 1 ≤ d := by omega
          rw [pairProd_congr hq_eq _ hq1]
          conv_rhs => rw [pairProd, Fin.prod_univ_castSucc]
          change X (Sum.inl ⟨prefixActiveCount ω.2 k / 2, hqlt'⟩) *
                pairProd d (prefixActiveCount ω.2 k / 2) hq_le *
                X (Sum.inr ⟨prefixActiveCount ω.2 k / 2, hqlt'⟩) +
              pairProd d (prefixActiveCount ω.2 k / 2) hq_le =
            pairProd d (prefixActiveCount ω.2 k / 2) hq_le *
              (1 + X (Sum.inl ⟨prefixActiveCount ω.2 k / 2, hqlt'⟩) *
                X (Sum.inr ⟨prefixActiveCount ω.2 k / 2, hqlt'⟩))
          ring
        · rw [hmul_entry (flipBit p1), hM01, hM11, mul_zero, mul_zero, add_zero]
      · have heven : prefixActiveCount ω.2 k % 2 = 0 := by omega
        obtain ⟨h1, h2⟩ := ihk.1 heven
        have hq_eq : prefixActiveCount ω.2 (k + 1) / 2 = prefixActiveCount ω.2 k / 2 := by omega
        have hM00 : rhoPoly (K := K) ω (⟨k, hk⟩, p0, p1) =
            X (Sum.inl ⟨prefixActiveCount ω.2 k / 2, hqlt⟩) := by
          dsimp only [rhoPoly]; rw [hp0_c, hp1_c]
          simp only [ha, Bool.true_eq_false, ↓reduceIte, hrank_eq, heven, and_self]
        have hM01 : rhoPoly (K := K) ω (⟨k, hk⟩, p0, flipBit p1) = 1 := by
          dsimp only [rhoPoly]; rw [hp0_c, hp1_c]
          simp only [ha, Bool.true_eq_false, ↓reduceIte, hrank_eq, heven,
            flipBit_ne, and_false, and_self]
        refine ⟨by omega, ?_, ?_⟩
        · rw [pairProd_congr hq_eq _ hq_le, hmul_entry p1, hM00]
          change restrictedPrefixProd (K := K) ω k hk_le 0 (pathVertex ω.1 ⟨k, _⟩) * _ +
              restrictedPrefixProd (K := K) ω k hk_le 0 (flipBit (pathVertex ω.1 ⟨k, _⟩)) * _ = _
          rw [h1, h2, zero_mul, add_zero, mul_comm]
          congr 3; ext; exact hq_eq.symm
        · rw [pairProd_congr hq_eq _ hq_le, hmul_entry (flipBit p1), hM01]
          change restrictedPrefixProd (K := K) ω k hk_le 0 (pathVertex ω.1 ⟨k, _⟩) * 1 +
              restrictedPrefixProd (K := K) ω k hk_le 0 (flipBit (pathVertex ω.1 ⟨k, _⟩)) * _ = _
          rw [h1, h2, zero_mul, add_zero, mul_one]

/-- Explicit formula for `IMM_d|_ρ` (Section 4, Part 1): `∏_{i < m} (1 + y_i z_i)` if `|A|` is
even, and `(∏_{i < m} (1 + y_i z_i)) * (1 + y_m)` if `|A|` is odd. -/
theorem applyRestriction_imm2 [CommSemiring K] {d : ℕ} (ω : SampleSpace d) :
    let m := mParam ω
    have hm : m ≤ d := Nat.le_trans (Nat.div_le_self _ 2) ((Finset.card_le_univ _).trans (by simp))
    if (activeSet ω.2).card % 2 = 0 then
      applyRestriction ω (imm2 K d) =
        ∏ r : Fin m, (1 + X (Sum.inl ⟨r.val, lt_of_lt_of_le r.isLt hm⟩) *
          X (Sum.inr ⟨r.val, lt_of_lt_of_le r.isLt hm⟩))
    else
      ∃ hmlt : m < d,
        applyRestriction ω (imm2 K d) =
          (∏ r : Fin m, (1 + X (Sum.inl ⟨r.val, lt_of_lt_of_le r.isLt hm⟩) *
            X (Sum.inr ⟨r.val, lt_of_lt_of_le r.isLt hm⟩))) *
            (1 + X (Sum.inl ⟨m, hmlt⟩)) := by
  have hrow := restrictedPrefixProd_row0 (K := K) ω d le_rfl
  dsimp only at hrow ⊢
  have hfull := prefixActiveCount_full ω.2
  have himm_eq : applyRestriction ω (imm2 K d) =
      restrictedPrefixProd (K := K) ω d le_rfl 0 (pathVertex ω.1 ⟨d, Nat.lt_succ_self d⟩) +
      restrictedPrefixProd (K := K) ω d le_rfl 0
        (flipBit (pathVertex ω.1 ⟨d, Nat.lt_succ_self d⟩)) := by
    have h1 : applyRestriction ω (imm2 K d) =
        ((imm2MatProd K d).map (applyRestriction ω)) 0 0 +
        ((imm2MatProd K d).map (applyRestriction ω)) 0 1 := by
      simp [imm2_eq_imm_add, Cslib.Circuits.Arithmetic.imm, imm2MatProd_eq_listProd,
        Matrix.map_apply]
    rw [h1, ← restrictedPrefixProd_full]
    generalize pathVertex ω.1 ⟨d, Nat.lt_succ_self d⟩ = p
    fin_cases p
    · rfl
    · exact add_comm _ _
  have hm_eq : prefixActiveCount ω.2 d / 2 = mParam ω := by rw [hfull, mParam]
  have hm_le : mParam ω ≤ d :=
    Nat.le_trans (Nat.div_le_self _ 2) ((Finset.card_le_univ _).trans (by simp))
  split_ifs with heven
  · have heven' : prefixActiveCount ω.2 d % 2 = 0 := by rw [hfull]; exact heven
    obtain ⟨h1, h2⟩ := hrow.1 heven'
    rw [himm_eq, h1, h2, add_zero, pairProd_congr hm_eq _ hm_le]
    rfl
  · have hodd' : prefixActiveCount ω.2 d % 2 ≠ 0 := by rw [hfull]; exact heven
    obtain ⟨hmlt, h1, h2⟩ := hrow.2 hodd'
    have hmlt' : mParam ω < d := by rw [← hm_eq]; exact hmlt
    refine ⟨hmlt', ?_⟩
    rw [himm_eq, h1, h2, pairProd_congr hm_eq _ hm_le]
    have hfin : (⟨prefixActiveCount ω.2 d / 2, hmlt⟩ : Fin d) = ⟨mParam ω, hmlt'⟩ := by
      ext; exact hm_eq
    rw [hfin]
    change X (Sum.inl ⟨mParam ω, hmlt'⟩) * pairProd d (mParam ω) hm_le +
        pairProd d (mParam ω) hm_le =
      pairProd d (mParam ω) hm_le * (1 + X (Sum.inl ⟨mParam ω, hmlt'⟩))
    ring

/-- **Lemma 17, Part 1 (`lem:rand-rest`)**: for every sample `ω` of Algorithm 1 (hence with
probability `1`), `rank(M_{(Y, Z)}(IMM_d|_ρ)) = 2 ^ m(ρ)`. -/
theorem rank_partialDerivMatrix_imm2_restriction [Field K] {d : ℕ} (ω : SampleSpace d) :
    (partialDerivMatrix (YSet ω) (ZSet ω) (applyRestriction ω (imm2 K d))).rank =
      2 ^ mParam ω := by
  have h := applyRestriction_imm2 (K := K) ω
  dsimp only at h
  set m := mParam ω
  have hm : m ≤ d := Nat.le_trans (Nat.div_le_self _ 2) ((Finset.card_le_univ _).trans (by simp))
  let y : Fin m → Fin d ⊕ Fin d := fun r => Sum.inl ⟨r.val, lt_of_lt_of_le r.isLt hm⟩
  let z : Fin m → Fin d ⊕ Fin d := fun r => Sum.inr ⟨r.val, lt_of_lt_of_le r.isLt hm⟩
  have hy_inj : Function.Injective y := fun a b hab => by
    have := Sum.inl_injective hab
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hz_inj : Function.Injective z := fun a b hab => by
    have := Sum.inr_injective hab
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hyz : ∀ i j, y i ≠ z j := fun _ _ h => by cases h
  have hZ_eq : ZSet ω = Finset.univ.image z := by
    ext w
    simp only [ZSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, z]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r.val, hr⟩, rfl⟩
    · rintro ⟨r, rfl⟩; exact ⟨⟨r.val, lt_of_lt_of_le r.isLt hm⟩, r.isLt, rfl⟩
  split_ifs at h with heven
  · have hY_eq : YSet ω = Finset.univ.image y := by
      ext w
      simp only [YSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, y]
      have hcard : ((activeSet ω.2).card + 1) / 2 = m := by dsimp only [m, mParam]; omega
      rw [hcard]
      constructor
      · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r.val, hr⟩, rfl⟩
      · rintro ⟨r, rfl⟩; exact ⟨⟨r.val, lt_of_lt_of_le r.isLt hm⟩, r.isLt, rfl⟩
    rw [h, hY_eq, hZ_eq]
    exact rank_partialDerivMatrix_prod_one_add_mul y z hy_inj hz_inj hyz
  · obtain ⟨hmlt, hpoly⟩ := h
    let yExtra : Fin d ⊕ Fin d := Sum.inl ⟨m, hmlt⟩
    have hY_eq : YSet ω = insert yExtra (Finset.univ.image y) := by
      ext w
      simp only [YSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, y, yExtra]
      have hcard : ((activeSet ω.2).card + 1) / 2 = m + 1 := by dsimp only [m, mParam]; omega
      rw [hcard]
      constructor
      · rintro ⟨r, hr, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
        · exact Or.inr ⟨⟨r.val, hlt⟩, rfl⟩
        · exact Or.inl (by congr 1; exact Fin.ext heq)
      · rintro (rfl | ⟨r, rfl⟩)
        · exact ⟨⟨m, hmlt⟩, Nat.lt_succ_self m, rfl⟩
        · exact ⟨⟨r.val, lt_of_lt_of_le r.isLt hm⟩, Nat.lt_succ_of_lt r.isLt, rfl⟩
    have hyE : ∀ i, y i ≠ yExtra := fun i h => by
      have := congrArg Fin.val (Sum.inl_injective h)
      exact ne_of_lt i.isLt this
    have hzE : ∀ i, z i ≠ yExtra := fun _ h => by dsimp only [z, yExtra] at h; cases h
    rw [hpoly, hY_eq, hZ_eq]
    exact rank_partialDerivMatrix_prod_one_add_mul_extra y z yExtra hy_inj hz_inj hyz hyE hzE

end Part1FullRank

end Papers.arxiv_1710_05481
