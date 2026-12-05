module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Z. Pashaei, B. Mashayekhy, H. Torabi, M.
   Abdullahi Rashid, "Small Loop Transfer Spaces with Respect to Subgroups of Fundamental
   Groups", arXiv:1704.07408, https://arxiv.org/abs/1704.07408. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1704_07408.Examples
public import Papers.arxiv_1704_07408.GeneralizedCoverings
public import Papers.arxiv_1704_07408.TopologyComparison
import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.WedgeSum
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Topology.Circle.Punctured

/-!
# Separating Relative Small Loop Transfer from SLT and SLSC Spaces

This module completes the topological analysis of the Harmonic Archipelago (`HarmonicArchipelago`)
and constructs the wedge-sum space `ExampleSpace = S¹ ∨ HA` (`TauCeti.WedgeSum`) separating
relative `H`-SLT spaces (for proper nontrivial open subgroups `H < π₁(X, x₀)`) from small loop
transfer (`IsSLTSpace`) and semilocally simply connected (`TauCeti.SemilocallySimplyConnectedSpace`)
spaces under standard Lean axioms. It also establishes the Harmonic Archipelago counterexample to
the converse of closedness of `H` in `π₁^wh` without `IsHSLTAt`, and the concrete counterexample on
`ExampleSpace` showing that right `H`-saturation cannot be omitted from the open-subset comparison
between `π₁^wh` and `π₁^qtop`.

## Main declarations

* `Papers.arxiv_1704_07408.haPetalLoop`,
  `Papers.arxiv_1704_07408.smallLoop_of_range_height_lt_one`,
  `Papers.arxiv_1704_07408.isSemilocallySmallGenerated_harmonicArchipelago`, and
  `Papers.arxiv_1704_07408.loopToFundamentalGroup_haPetalLoop_ne_one`.
* `Papers.arxiv_1704_07408.discreteTopology_whiskerFundamentalGroup_of_semilocallySimplyConnectedAt`
  (`WhiskerFundamentalGroup` discreteness at SLSC points),
  `Papers.arxiv_1704_07408.haAnchorPoint`,
  `Papers.arxiv_1704_07408.isClosed_whisker_bot_haAnchorPoint`, and
  `Papers.arxiv_1704_07408.not_isHomotopicallyHausdorff_haAnchorPoint`.
* `Papers.arxiv_1704_07408.ExampleSpace`, `Papers.arxiv_1704_07408.exampleBasepoint`,
  `Papers.arxiv_1704_07408.instLocallyPathConnectedSpaceExampleSpace`,
  `Papers.arxiv_1704_07408.isSemilocallySmallGenerated_exampleSpace`,
  `Papers.arxiv_1704_07408.isOpen_qtop_smallGeneratedSubgroup_exampleSpace`,
  `Papers.arxiv_1704_07408.isHSLTSpace_exampleSpace_smallGeneratedSubgroup`,
  `Papers.arxiv_1704_07408.smallGeneratedSubgroup_exampleSpace_ne_top`,
  `Papers.arxiv_1704_07408.smallGeneratedSubgroup_exampleSpace_ne_bot`,
  `Papers.arxiv_1704_07408.not_isSLTSpace_exampleSpace`,
  `Papers.arxiv_1704_07408.not_semilocallySimplyConnectedSpace_exampleSpace`, and
  `Papers.arxiv_1704_07408.example310_separates_isHSLTSpace_from_isSLTSpace`.
* `Papers.arxiv_1704_07408.exampleAnchorPoint` and
  `Papers.arxiv_1704_07408.exampleSpace_counterexample_cor33`.

## Source correspondence

* Section 2 (`main.tex`, line 384): discreteness of `π₁^wh(X, x)` at semilocally simply connected
  points and the Harmonic Archipelago witness for closed `⊥` without homotopical Hausdorffness.
* Section 3 (`main.tex`, lines 682–687): Example 3.10 on the wedge space `S¹ ∨ HA`.
* Section 3 (`main.tex`, lines 575–577): counterexample to Corollary 3.3 without right
  `H`-saturation.

## Formalization notes

* Corollary 3.3 (`main.tex`, lines 575–577) omits right `H`-saturation of `U ⊆ π₁(X, x₀)`;
  `exampleSpace_counterexample_cor33` exhibits a subset `U = H ∪ {g₀}` containing the normal
  subgroup `H = smallGeneratedSubgroup ExampleSpace x₁` at a point `x₁` where `ExampleSpace` is
  `H`-SLT, `U` is open in `whiskerGroupTopology`, and `U` is not open in `qtopTopology`.
-/

public section
noncomputable section

open scoped unitInterval BigOperators
open Set Filter Topology

namespace Papers.arxiv_1704_07408

/-! ### Path-homotopy, closed-cover, and Harmonic Archipelago graph helpers -/

section Preliminaries

private lemma path_homotopic_of_map {X : Type*} [TopologicalSpace X] {x y : X}
    {γ₀ γ₁ : Path x y} (F : I × I → X) (hF : Continuous F)
    (h0 : ∀ t, F (0, t) = γ₀ t) (h1 : ∀ t, F (1, t) = γ₁ t)
    (hs0 : ∀ s, F (s, 0) = x) (hs1 : ∀ s, F (s, 1) = y) : γ₀.Homotopic γ₁ :=
  ⟨{ toFun := F, continuous_toFun := hF, map_zero_left := h0, map_one_left := h1,
     prop' := fun s _ ht ↦ ht.elim (fun h ↦ h ▸ (hs0 s).trans γ₀.source.symm)
       (fun h ↦ h ▸ (hs1 s).trans γ₀.target.symm) }⟩

private lemma mapOfEq_loopToFundamentalGroup_cast {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {x₀ : X} {y₀ : Y} (hf : f x₀ = y₀) (γ : Path x₀ x₀) :
    FundamentalGroup.mapOfEq f hf (loopToFundamentalGroup γ) =
      loopToFundamentalGroup ((γ.map f.continuous).cast hf.symm hf.symm) := by
  subst hf
  rw [FundamentalGroup.mapOfEq_rfl, loopToFundamentalGroup_def,
    TauCeti.FundamentalGroup.map_fromPath f x₀ γ, loopToFundamentalGroup_def]
  rfl

private lemma continuous_of_closed_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F₁ F₂ : Set X} (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hcov : ∀ x, x ∈ F₁ ∨ x ∈ F₂)
    {f g₁ g₂ : X → Y} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (heq₁ : ∀ x ∈ F₁, f x = g₁ x) (heq₂ : ∀ x ∈ F₂, f x = g₂ x) : Continuous f := by
  rw [continuous_iff_isClosed]; intro C hC
  have hpre : f ⁻¹' C = (F₁ ∩ g₁ ⁻¹' C) ∪ (F₂ ∩ g₂ ⁻¹' C) := by
    ext x; simp only [mem_preimage, mem_union, mem_inter_iff]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · rcases hcov x with h1 | h2
      · exact Or.inl ⟨h1, heq₁ x h1 ▸ hx⟩
      · exact Or.inr ⟨h2, heq₂ x h2 ▸ hx⟩
    · rintro (⟨h1, hx⟩ | ⟨h2, hx⟩)
      · rwa [heq₁ x h1]
      · rwa [heq₂ x h2]
  rw [hpre]
  exact (hF₁.inter (hC.preimage hg₁)).union (hF₂.inter (hC.preimage hg₂))

private lemma continuous_haGraphLift_of_continuous {Z : Type*} [TopologicalSpace Z]
    {f : Z → ℝ × ℝ} (hf : Continuous f) (hmem : ∀ z, f z ∈ haBaseDisk)
    (hh : Continuous (fun z ↦ haHeight (f z))) :
    Continuous (fun z ↦ haGraphLift (hmem z)) := by
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  have hval : (Subtype.val ∘ fun z ↦ haGraphLift (hmem z)) =
      fun z ↦ haVec (f z).1 (f z).2 (haHeight (f z)) := by
    funext z; ext i; fin_cases i <;> simp
  rw [hval]
  exact continuous_haVec.comp ((continuous_fst.comp hf).prodMk ((continuous_snd.comp hf).prodMk hh))

private lemma haHeight_eq_zero_of_on_circle {n : ℕ} {q : ℝ × ℝ}
    (hq : (q.1 - haRadius n) ^ 2 + q.2 ^ 2 = (haRadius n) ^ 2) : haHeight q = 0 := by
  refine haHeight_eq_zero_of_forall_ge fun k ↦ ?_
  by_contra hlt
  have hdist : dist q (haBumpCenter k) ≤ haBumpRho k := (not_le.mp hlt).le
  have hq1_pos : 0 < q.1 := (haBump_pos_and_parabola hdist).1
  by_cases hnk : n ≤ k
  · nlinarith [haBump_inside_disk hdist, haRadius_antitone hnk]
  · nlinarith [haBump_outside_next_disk hdist,
      haRadius_antitone (Nat.succ_le_of_lt (not_le.mp hnk))]

private lemma exists_two_mul_haBumpRho_lt {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, 2 * haBumpRho N < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hr_lt : haRadius N < ε := by
    rw [haRadius_def, div_lt_iff₀ (by positivity)]
    nlinarith [(div_lt_iff₀ hε).mp hN]
  exact ⟨N, by linarith [four_mul_haBumpRho_lt N, haBumpRho_pos N, haRadius_pos (N + 1)]⟩

end Preliminaries

/-! ### Harmonic Archipelago petal loops -/

section PetalLoops

private def haPetalXY (n : ℕ) (t : I) : ℝ × ℝ :=
  (haRadius n * (1 - Real.cos (2 * Real.pi * (t : ℝ))),
    haRadius n * Real.sin (2 * Real.pi * (t : ℝ)))

private lemma haPetalXY_on_circle (n : ℕ) (t : I) :
    ((haPetalXY n t).1 - haRadius n) ^ 2 + (haPetalXY n t).2 ^ 2 = (haRadius n) ^ 2 := by
  dsimp [haPetalXY]
  calc (haRadius n * (1 - Real.cos (2 * Real.pi * (t : ℝ))) - haRadius n) ^ 2 +
          (haRadius n * Real.sin (2 * Real.pi * (t : ℝ))) ^ 2
      = (haRadius n) ^ 2 *
          (Real.cos (2 * Real.pi * (t : ℝ)) ^ 2 + Real.sin (2 * Real.pi * (t : ℝ)) ^ 2) := by ring
    _ = (haRadius n) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma haPetalXY_mem_haBaseDisk (n : ℕ) (t : I) : haPetalXY n t ∈ haBaseDisk := by
  rw [mem_haBaseDisk_iff]
  have hx_nn : 0 ≤ (haPetalXY n t).1 :=
    mul_nonneg (haRadius_pos n).le (sub_nonneg.mpr (Real.cos_le_one _))
  nlinarith [haPetalXY_on_circle n t, haRadius_le_one n]

private lemma haHeight_haPetalXY (n : ℕ) (t : I) : haHeight (haPetalXY n t) = 0 :=
  haHeight_eq_zero_of_on_circle (haPetalXY_on_circle n t)

/-- The `n`-th boundary-circle petal loop in `HarmonicArchipelago` based at `haBasepoint`,
parametrizing `(x - r_n)² + y² = r_n²` at height `z = 0`. -/
def haPetalLoop (n : ℕ) : Path haBasepoint haBasepoint where
  toFun t := haGraphLift (haPetalXY_mem_haBaseDisk n t)
  continuous_toFun := by
    refine continuous_haGraphLift_of_continuous (by unfold haPetalXY; fun_prop)
      (haPetalXY_mem_haBaseDisk n) ?_
    rw [funext (haHeight_haPetalXY n)]; exact continuous_const
  source' := by rw [eq_haBasepoint_iff]; ext <;> simp [haPetalXY]
  target' := by rw [eq_haBasepoint_iff]; ext <;> simp [haPetalXY]

@[simp] theorem coe_haPetalLoop_zero (n : ℕ) (t : I) :
    (haPetalLoop n t).1 0 = haRadius n * (1 - Real.cos (2 * Real.pi * (t : ℝ))) := by
  change (haGraphLift (haPetalXY_mem_haBaseDisk n t)).1 0 = _
  simp [haPetalXY]

@[simp] theorem coe_haPetalLoop_one (n : ℕ) (t : I) :
    (haPetalLoop n t).1 1 = haRadius n * Real.sin (2 * Real.pi * (t : ℝ)) := by
  change (haGraphLift (haPetalXY_mem_haBaseDisk n t)).1 1 = _
  simp [haPetalXY]

@[simp] theorem coe_haPetalLoop_two (n : ℕ) (t : I) : (haPetalLoop n t).1 2 = 0 := by
  change (haGraphLift (haPetalXY_mem_haBaseDisk n t)).1 2 = 0
  rw [coe_haGraphLift_two]
  exact haHeight_haPetalXY n t

end PetalLoops

/-! ### Simultaneous bump-flattening and disk-retraction small-loop theorem -/

section SmallLoopsHA

private def bumpRadial (k : ℕ) (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  haBumpCenter k +
    ((1 - s) + s * max 1 (haBumpRho k / dist p (haBumpCenter k))) • (p - haBumpCenter k)

private lemma flatten_loop_of_height_lt_one
    (β : Path haBasepoint haBasepoint) (hβ : ∀ t : I, (β t).1 2 < 1) :
    ∃ β₁ : Path haBasepoint haBasepoint, β.Homotopic β₁ ∧ ∀ t : I, (β₁ t).1 2 = 0 := by
  classical
  let b : I → ℝ × ℝ := fun t ↦ ((β t).1 0, (β t).1 1)
  have hb_cont : Continuous b :=
    ((continuous_haCoord 0).comp β.continuous).prodMk ((continuous_haCoord 1).comp β.continuous)
  have hb_disk : ∀ t : I, b t ∈ haBaseDisk := fun t ↦ (harmonicArchipelago_spec (β t)).1
  have hb_height : ∀ t : I, haHeight (b t) = (β t).1 2 :=
    fun t ↦ (harmonicArchipelago_spec (β t)).2.symm
  have hb_dist_pos : ∀ (t : I) (k : ℕ), 0 < dist (b t) (haBumpCenter k) := fun t k ↦
    dist_pos.mpr fun heq ↦ by
      have h1 : haHeight (b t) = 1 := by rw [heq, haHeight_bumpCenter]
      linarith [hb_height t, hβ t]
  let Ψ : I × I → ℝ × ℝ := fun st ↦
    if h : ∃ k : ℕ, dist (b st.2) (haBumpCenter k) < haBumpRho k then
      bumpRadial (Classical.choose h) (st.1 : ℝ) (b st.2)
    else b st.2
  have hΨ_not : ∀ st : I × I,
      (¬ ∃ k : ℕ, dist (b st.2) (haBumpCenter k) < haBumpRho k) → Ψ st = b st.2 :=
    fun st hnot ↦ dite_eq_right_iff.mpr fun h ↦ (hnot h).elim
  have hΨ_on_bump : ∀ (st : I × I) {k : ℕ},
      dist (b st.2) (haBumpCenter k) < haBumpRho k →
      Ψ st = haBumpCenter k +
        ((1 - (st.1 : ℝ)) + (st.1 : ℝ) * (haBumpRho k / dist (b st.2) (haBumpCenter k))) •
          (b st.2 - haBumpCenter k) := by
    intro st k hk
    have hmax : max 1 (haBumpRho k / dist (b st.2) (haBumpCenter k)) =
        haBumpRho k / dist (b st.2) (haBumpCenter k) :=
      max_eq_right ((one_le_div (hb_dist_pos st.2 k)).mpr hk.le)
    dsimp only [Ψ]
    split_ifs with hex
    · have hchoose : Classical.choose hex = k := by
        by_contra hne; exact haBump_disjoint hne (Classical.choose_spec hex).le hk.le
      simp [bumpRadial, hchoose, hmax]
    · exact (hex ⟨k, hk⟩).elim
  have hΨ_eq_bumpRadial : ∀ (st : I × I) (k₀ : ℕ),
      (∀ m : ℕ, m ≠ k₀ → haBumpRho m ≤ dist (b st.2) (haBumpCenter m)) →
      Ψ st = bumpRadial k₀ (st.1 : ℝ) (b st.2) := by
    intro st k₀ hother
    by_cases hk₀ : dist (b st.2) (haBumpCenter k₀) < haBumpRho k₀
    · rw [hΨ_on_bump st hk₀, bumpRadial,
        max_eq_right ((one_le_div (hb_dist_pos st.2 k₀)).mpr hk₀.le)]
    · have hnot : ¬ ∃ m : ℕ, dist (b st.2) (haBumpCenter m) < haBumpRho m := by
        rintro ⟨m, hm⟩
        rcases eq_or_ne m k₀ with rfl | hmk
        · exact hk₀ hm
        · exact not_le_of_gt hm (hother m hmk)
      rw [hΨ_not st hnot, bumpRadial, max_eq_left (div_le_one_of_le₀ (not_lt.mp hk₀) dist_nonneg),
        mul_one, sub_add_cancel, one_smul, add_sub_cancel]
  have hΨ_dist_bump : ∀ (st : I × I) {k : ℕ},
      dist (b st.2) (haBumpCenter k) < haBumpRho k →
      dist (Ψ st) (haBumpCenter k) =
        (1 - (st.1 : ℝ)) * dist (b st.2) (haBumpCenter k) + (st.1 : ℝ) * haBumpRho k := by
    intro st k hk
    let d := dist (b st.2) (haBumpCenter k)
    have hd_pos : 0 < d := hb_dist_pos st.2 k
    have hcoef_nn : 0 ≤ (1 - (st.1 : ℝ)) + (st.1 : ℝ) * (haBumpRho k / d) :=
      add_nonneg (sub_nonneg.mpr st.1.2.2)
        (mul_nonneg st.1.2.1 (div_nonneg (haBumpRho_pos k).le hd_pos.le))
    rw [hΨ_on_bump st hk, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hcoef_nn, ← dist_eq_norm]
    calc ((1 - (st.1 : ℝ)) + (st.1 : ℝ) * (haBumpRho k / d)) * d
        = (1 - (st.1 : ℝ)) * d + (st.1 : ℝ) * ((haBumpRho k / d) * d) := by ring
      _ = (1 - (st.1 : ℝ)) * d + (st.1 : ℝ) * haBumpRho k := by rw [div_mul_cancel₀ _ hd_pos.ne']
  have hΨ_cont : Continuous Ψ := by
    rw [continuous_iff_continuousAt]; intro st₀
    by_cases hb0 : b st₀.2 = (0, 0)
    · have hΨ0 : Ψ st₀ = (0, 0) := by
        rw [hΨ_not st₀, hb0]
        rintro ⟨k, hk⟩
        have hp := (haBump_pos_and_parabola hk.le).1; rw [hb0] at hp; exact lt_irrefl 0 hp
      rw [Metric.continuousAt_iff]; intro ε hε
      obtain ⟨N, hN_rho⟩ := exists_two_mul_haBumpRho_lt (half_pos hε)
      let W : Set (I × I) := {st | (b st.2).1 ^ 2 + (b st.2).2 ^ 2 < (haGap N) ^ 2 ∧
        dist (b st.2) (0, 0) < ε / 2}
      have hb2 : Continuous (fun st : I × I ↦ b st.2) := hb_cont.comp continuous_snd
      have hW_open : IsOpen W :=
        (isOpen_lt (((continuous_fst.comp hb2).pow 2).add ((continuous_snd.comp hb2).pow 2))
          continuous_const).inter (isOpen_lt (hb2.dist continuous_const) continuous_const)
      have hst₀W : st₀ ∈ W :=
        ⟨by simp [hb0, sq_pos_of_pos (haGap_pos N)], by simp [hb0, half_pos hε]⟩
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hW_open.mem_nhds hst₀W)
      refine ⟨δ, hδ, fun st hst ↦ ?_⟩
      obtain ⟨hsq_lt, hdist_lt⟩ := hball hst
      rw [hΨ0]
      have hstep : dist (Ψ st) (b st.2) ≤ ε / 2 := by
        by_cases hex : ∃ k : ℕ, dist (b st.2) (haBumpCenter k) < haBumpRho k
        · obtain ⟨k, hk⟩ := hex
          have hk_gt : N < k := by
            by_contra hle
            exact not_le_of_gt hsq_lt (haBump_norm_sq_ge_haGap_of_le (not_lt.mp hle) hk.le)
          have hd_le : dist (Ψ st) (haBumpCenter k) ≤ haBumpRho k := by
            rw [hΨ_dist_bump st hk]; nlinarith [st.1.2.1, st.1.2.2, hk]
          have htri : dist (Ψ st) (b st.2) ≤ 2 * haBumpRho k := by
            have := dist_triangle (Ψ st) (haBumpCenter k) (b st.2)
            rw [dist_comm (haBumpCenter k)] at this; linarith [hk]
          exact htri.trans ((mul_le_mul_of_nonneg_left (haBumpRho_antitone hk_gt.le)
            (by norm_num)).trans hN_rho.le)
        · rw [hΨ_not st hex, dist_self]; exact (half_pos hε).le
      exact (dist_triangle (Ψ st) (b st.2) (0, 0)).trans_lt (by linarith)
    · have hr_pos : 0 < (b st₀.2).1 ^ 2 + (b st₀.2).2 ^ 2 := by
        by_contra hle
        exact hb0 (Prod.ext (by nlinarith [sq_nonneg (b st₀.2).1, sq_nonneg (b st₀.2).2])
          (by nlinarith [sq_nonneg (b st₀.2).1, sq_nonneg (b st₀.2).2]))
      obtain ⟨N, hN⟩ := exists_haGap_lt (Real.sqrt_pos.mpr (half_pos hr_pos))
      have hN_sq : (haGap N) ^ 2 < ((b st₀.2).1 ^ 2 + (b st₀.2).2 ^ 2) / 2 := by
        have h := pow_lt_pow_left₀ hN (haGap_pos N).le two_ne_zero
        rwa [Real.sq_sqrt (half_pos hr_pos).le] at h
      let U₀ : Set (ℝ × ℝ) := {q | (haGap N) ^ 2 < q.1 ^ 2 + q.2 ^ 2}
      have hU₀_open : IsOpen U₀ := isOpen_lt continuous_const (by fun_prop)
      have hb_U₀ : b st₀.2 ∈ U₀ := by change (haGap N) ^ 2 < _; linarith
      have hU₀_gt : ∀ q ∈ U₀, ∀ m : ℕ, N < m → haBumpRho m < dist q (haBumpCenter m) := by
        intro q hq m hm; by_contra hle
        exact not_lt_of_ge (haBump_norm_sq_lt_haGap_of_gt hm (not_lt.mp hle)).1.le hq
      by_cases hex₀ : ∃ k₀ ∈ Finset.range (N + 1),
          dist (b st₀.2) (haBumpCenter k₀) ≤ haBumpRho k₀
      · obtain ⟨k₀, _, hk₀_le⟩ := hex₀
        let O : Set (I × I) := {st | b st.2 ∈ U₀} ∩
          ⋂ m ∈ (Finset.range (N + 1)).erase k₀,
            {st : I × I | haBumpRho m < dist (b st.2) (haBumpCenter m)}
        have hO_open : IsOpen O :=
          (hU₀_open.preimage (hb_cont.comp continuous_snd)).inter
            ((Finset.finite_toSet _).isOpen_biInter fun _ _ ↦
              isOpen_lt continuous_const (by fun_prop))
        have hst₀O : st₀ ∈ O := ⟨hb_U₀, mem_iInter₂.mpr fun m hm ↦ by
          by_contra hle; exact haBump_disjoint (Finset.mem_erase.mp hm).1 (not_lt.mp hle) hk₀_le⟩
        have hΨ_O : ∀ st ∈ O, Ψ st = bumpRadial k₀ (st.1 : ℝ) (b st.2) := by
          intro st ⟨hst_U₀, hst_inter⟩
          refine hΨ_eq_bumpRadial st k₀ fun m hmk ↦ ?_
          by_cases hmN : m ≤ N
          · exact (mem_iInter₂.mp hst_inter m
              (Finset.mem_erase.mpr ⟨hmk, Finset.mem_range.mpr (Nat.lt_succ_of_le hmN)⟩)).le
          · exact (hU₀_gt (b st.2) hst_U₀ m (not_le.mp hmN)).le
        have hrad_cont : ContinuousAt
            (fun st : I × I ↦ bumpRadial k₀ (st.1 : ℝ) (b st.2)) st₀ := by
          unfold bumpRadial
          have hd_cont : ContinuousAt (fun st : I × I ↦ dist (b st.2) (haBumpCenter k₀)) st₀ :=
            ((hb_cont.comp continuous_snd).dist continuous_const).continuousAt
          have hdiv_cont : ContinuousAt
              (fun st : I × I ↦ haBumpRho k₀ / dist (b st.2) (haBumpCenter k₀)) st₀ :=
            continuousAt_const.div hd_cont (hb_dist_pos st₀.2 k₀).ne'
          have hs_cont : ContinuousAt (fun st : I × I ↦ (st.1 : ℝ)) st₀ :=
            (continuous_subtype_val.comp continuous_fst).continuousAt
          have hcoef : ContinuousAt (fun st : I × I ↦ (1 - (st.1 : ℝ)) +
              (st.1 : ℝ) * max 1 (haBumpRho k₀ / dist (b st.2) (haBumpCenter k₀))) st₀ :=
            (continuousAt_const.sub hs_cont).add (hs_cont.mul (continuousAt_const.max hdiv_cont))
          exact continuousAt_const.add
            (hcoef.smul (((hb_cont.comp continuous_snd).sub continuous_const).continuousAt))
        exact hrad_cont.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hO_open.mem_nhds hst₀O) hΨ_O)
      · push Not at hex₀
        let O : Set (I × I) := {st | b st.2 ∈ U₀} ∩
          ⋂ m ∈ Finset.range (N + 1), {st : I × I | haBumpRho m < dist (b st.2) (haBumpCenter m)}
        have hO_open : IsOpen O :=
          (hU₀_open.preimage (hb_cont.comp continuous_snd)).inter
            ((Finset.finite_toSet _).isOpen_biInter fun _ _ ↦
              isOpen_lt continuous_const (by fun_prop))
        have hst₀O : st₀ ∈ O := ⟨hb_U₀, mem_iInter₂.mpr hex₀⟩
        have hΨ_O : ∀ st ∈ O, Ψ st = (b ∘ Prod.snd) st := by
          intro st ⟨hst_U₀, hst_inter⟩
          refine hΨ_not st ?_
          rintro ⟨m, hm⟩
          by_cases hmN : m ≤ N
          · exact lt_asymm hm (mem_iInter₂.mp hst_inter m
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hmN)))
          · exact lt_asymm hm (hU₀_gt (b st.2) hst_U₀ m (not_le.mp hmN))
        exact (hb_cont.comp continuous_snd).continuousAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hO_open.mem_nhds hst₀O) hΨ_O)
  have hΨ_disk : ∀ st : I × I, Ψ st ∈ haBaseDisk := by
    intro st
    by_cases hex : ∃ k : ℕ, dist (b st.2) (haBumpCenter k) < haBumpRho k
    · obtain ⟨k, hk⟩ := hex
      refine (haBump_pos_and_parabola (n := k) ?_).2.2
      rw [hΨ_dist_bump st hk]; nlinarith [st.1.2.1, st.1.2.2, hk]
    · rw [hΨ_not st hex]; exact hb_disk st.2
  have hΨ_height : ∀ st : I × I, haHeight (Ψ st) = (1 - (st.1 : ℝ)) * (β st.2).1 2 := by
    intro st; rw [← hb_height st.2]
    by_cases hex : ∃ k : ℕ, dist (b st.2) (haBumpCenter k) < haBumpRho k
    · obtain ⟨k, hk⟩ := hex; rw [haHeight_eq_of_lt hk]
      rcases eq_or_lt_of_le st.1.2.2 with hs1 | hs_lt
      · have hd1 : dist (Ψ st) (haBumpCenter k) = haBumpRho k := by
          rw [hΨ_dist_bump st hk, hs1]; ring
        have h0 : haHeight (Ψ st) = 0 := haHeight_eq_zero_of_forall_ge fun m ↦ by
          rcases eq_or_ne m k with rfl | hmk
          · exact hd1.ge
          · by_contra hlt; exact haBump_disjoint hmk (not_le.mp hlt).le hd1.le
        rw [h0, hs1]; ring
      · have hd_lt : dist (Ψ st) (haBumpCenter k) < haBumpRho k := by
          rw [hΨ_dist_bump st hk]; nlinarith [sub_pos.mpr hs_lt, hk]
        rw [haHeight_eq_of_lt hd_lt, hΨ_dist_bump st hk]
        have hρ_ne : haBumpRho k ≠ 0 := (haBumpRho_pos k).ne'
        field_simp; ring
    · have hnot := hex; push Not at hex
      rw [hΨ_not st hnot, haHeight_eq_zero_of_forall_ge hex, mul_zero]
  have hcont_H : Continuous (fun st : I × I ↦ haGraphLift (hΨ_disk st)) := by
    refine continuous_haGraphLift_of_continuous hΨ_cont hΨ_disk ?_
    rw [funext hΨ_height]
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_haCoord 2).comp (β.continuous.comp continuous_snd))
  have hΨ_end : ∀ (s : I) (t : I), b t = (0, 0) → haGraphLift (hΨ_disk (s, t)) = haBasepoint := by
    intro s t hbt
    have hnot : ¬ ∃ k : ℕ, dist (b t) (haBumpCenter k) < haBumpRho k := by
      rintro ⟨k, hk⟩
      have hp := (haBump_pos_and_parabola hk.le).1; rw [hbt] at hp; exact lt_irrefl 0 hp
    rw [eq_haBasepoint_iff, coe_haGraphLift_zero, coe_haGraphLift_one, Prod.mk.eta,
      hΨ_not (s, t) hnot, hbt]
  let β₁ : Path haBasepoint haBasepoint :=
    { toFun := fun t ↦ haGraphLift (hΨ_disk (1, t))
      continuous_toFun := hcont_H.comp (continuous_const.prodMk continuous_id)
      source' := hΨ_end 1 0 (by simp [b])
      target' := hΨ_end 1 1 (by simp [b]) }
  refine ⟨β₁, path_homotopic_of_map (fun st ↦ haGraphLift (hΨ_disk st)) hcont_H
    (fun t ↦ ?_) (fun _ ↦ rfl) (fun s ↦ hΨ_end s 0 (by simp [b]))
    (fun s ↦ hΨ_end s 1 (by simp [b])), fun t ↦ ?_⟩
  · have h0 : Ψ (0, t) = b t := by
      by_cases hex : ∃ k : ℕ, dist (b t) (haBumpCenter k) < haBumpRho k
      · obtain ⟨k, hk⟩ := hex; rw [hΨ_on_bump (0, t) hk]; simp
      · exact hΨ_not (0, t) hex
    apply Subtype.ext; ext i; fin_cases i <;> simp [h0, b, (harmonicArchipelago_spec (β t)).2]
  · change (haGraphLift (hΨ_disk (1, t))).1 2 = 0
    rw [coe_haGraphLift_two, hΨ_height (1, t)]; simp

/-- Every loop `β` at `haBasepoint` in `HarmonicArchipelago` avoiding the peak height `z = 1`
represents an element of `smallLoopSubgroup HarmonicArchipelago haBasepoint`. -/
theorem smallLoop_of_range_height_lt_one
    {β : Path haBasepoint haBasepoint} (hβ : ∀ t : I, (β t).1 2 < 1) :
    loopToFundamentalGroup β ∈ smallLoopSubgroup HarmonicArchipelago haBasepoint := by
  obtain ⟨β₁, hββ₁, hβ₁_z⟩ := flatten_loop_of_height_lt_one β hβ
  rw [mem_smallLoopSubgroup_iff]; intro V hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 / ε)
  have h2r_lt : 2 * haRadius N < ε := by
    rw [haRadius_def, show 2 * (1 / ((N : ℝ) + 1)) = 2 / ((N : ℝ) + 1) by ring,
      div_lt_iff₀ (by positivity)]
    nlinarith [(div_lt_iff₀ hε).mp hN_gt]
  let r := haRadius N
  have hr_pos : 0 < r := haRadius_pos N
  let b₁ : I → ℝ × ℝ := fun t ↦ ((β₁ t).1 0, (β₁ t).1 1)
  have hb₁_cont : Continuous b₁ :=
    ((continuous_haCoord 0).comp β₁.continuous).prodMk ((continuous_haCoord 1).comp β₁.continuous)
  have hb₁_disk : ∀ t : I, b₁ t ∈ haBaseDisk := fun t ↦ (harmonicArchipelago_spec (β₁ t)).1
  have hb₁_height : ∀ t : I, haHeight (b₁ t) = 0 :=
    fun t ↦ (harmonicArchipelago_spec (β₁ t)).2.symm.trans (hβ₁_z t)
  let c : I → ℝ × ℝ → ℝ := fun u p ↦
    if p.1 ^ 2 + p.2 ^ 2 ≤ 2 * r * p.1 then 1
    else (1 - (u : ℝ)) + (u : ℝ) * (2 * r * p.1 / (p.1 ^ 2 + p.2 ^ 2))
  have hc_bounds : ∀ (u : I) {p : ℝ × ℝ}, p ∈ haBaseDisk → 0 ≤ c u p ∧ c u p ≤ 1 := by
    intro u p hp
    have hp1_nn : 0 ≤ p.1 := haBaseDisk_fst_nonneg hp
    dsimp only [c]; split_ifs with hle
    · exact ⟨zero_le_one, le_rfl⟩
    · have hlt := not_le.mp hle
      have hd_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := lt_of_le_of_lt (by positivity) hlt
      exact ⟨add_nonneg (sub_nonneg.mpr u.2.2) (mul_nonneg u.2.1
          (div_nonneg (by positivity) hd_pos.le)),
        by nlinarith [u.2.1, u.2.2, (div_le_one hd_pos).mpr hlt.le]⟩
  let R : I × I → ℝ × ℝ := fun ut ↦ c ut.1 (b₁ ut.2) • b₁ ut.2
  have hR_disk : ∀ ut : I × I, R ut ∈ haBaseDisk := fun ut ↦ by
    obtain ⟨hc0, hc1⟩ := hc_bounds ut.1 (hb₁_disk ut.2)
    simpa [R] using convex_haBaseDisk (hb₁_disk ut.2)
      (by simp : ((0 : ℝ), (0 : ℝ)) ∈ haBaseDisk) hc0 (sub_nonneg.mpr hc1) (by ring)
  have hR_cont : Continuous R := by
    rw [continuous_iff_continuousAt]; intro ut₀
    by_cases hb0 : b₁ ut₀.2 = (0, 0)
    · have hR0 : R ut₀ = (0 : ℝ × ℝ) := by ext <;> simp [R, hb0]
      rw [ContinuousAt, hR0, tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun ut : I × I ↦ ‖b₁ ut.2‖)
        (fun _ ↦ norm_nonneg _) (fun ut ↦ ?_) ?_
      · obtain ⟨hc0, hc1⟩ := hc_bounds ut.1 (hb₁_disk ut.2)
        rw [norm_smul, Real.norm_of_nonneg hc0]
        exact mul_le_of_le_one_left (norm_nonneg _) hc1
      · have hb0' : b₁ ut₀.2 = (0 : ℝ × ℝ) := hb0
        have hbt : Tendsto (fun ut : I × I ↦ b₁ ut.2) (𝓝 ut₀) (𝓝 (0 : ℝ × ℝ)) := by
          rw [← hb0']; exact (hb₁_cont.comp continuous_snd).continuousAt
        exact tendsto_zero_iff_norm_tendsto_zero.mp hbt
    · have hd0 : (b₁ ut₀.2).1 ^ 2 + (b₁ ut₀.2).2 ^ 2 ≠ 0 := fun h0 ↦
        hb0 (Prod.ext (by nlinarith [sq_nonneg (b₁ ut₀.2).1, sq_nonneg (b₁ ut₀.2).2])
          (by nlinarith [sq_nonneg (b₁ ut₀.2).1, sq_nonneg (b₁ ut₀.2).2]))
      let O : Set (I × I) := {ut | (b₁ ut.2).1 ^ 2 + (b₁ ut.2).2 ^ 2 ≠ 0}
      have hO_open : IsOpen O := isOpen_ne_fun (by fun_prop) continuous_const
      let g : I × I → ℝ × ℝ := fun ut ↦
        ((1 - (ut.1 : ℝ)) + (ut.1 : ℝ) *
          min 1 (2 * r * (b₁ ut.2).1 / ((b₁ ut.2).1 ^ 2 + (b₁ ut.2).2 ^ 2))) • b₁ ut.2
      have hR_eq : ∀ ut ∈ O, R ut = g ut := by
        intro ut hut
        have hd_pos : 0 < (b₁ ut.2).1 ^ 2 + (b₁ ut.2).2 ^ 2 :=
          lt_of_le_of_ne (by positivity) (Ne.symm hut)
        dsimp only [R, c, g]; split_ifs with hle
        · rw [min_eq_left ((one_le_div hd_pos).mpr hle), mul_one, sub_add_cancel]
        · rw [min_eq_right ((div_le_one hd_pos).mpr (not_le.mp hle).le)]
      have hg_cont : ContinuousAt g ut₀ := by
        dsimp only [g]
        have hu_cont : ContinuousAt (fun ut : I × I ↦ (ut.1 : ℝ)) ut₀ :=
          (continuous_subtype_val.comp continuous_fst).continuousAt
        have hb1_at : ContinuousAt (fun ut : I × I ↦ b₁ ut.2) ut₀ :=
          (hb₁_cont.comp continuous_snd).continuousAt
        have hc1 : ContinuousAt (fun ut : I × I ↦ (b₁ ut.2).1) ut₀ := hb1_at.fst
        have hc2 : ContinuousAt (fun ut : I × I ↦ (b₁ ut.2).2) ut₀ := hb1_at.snd
        have hcoef : ContinuousAt (fun ut : I × I ↦ (1 - (ut.1 : ℝ)) + (ut.1 : ℝ) *
            min 1 (2 * r * (b₁ ut.2).1 / ((b₁ ut.2).1 ^ 2 + (b₁ ut.2).2 ^ 2))) ut₀ :=
          (continuousAt_const.sub hu_cont).add (hu_cont.mul
            (continuousAt_const.min ((continuousAt_const.mul hc1).div
              ((hc1.pow 2).add (hc2.pow 2)) hd0)))
        exact hcoef.smul hb1_at
      exact hg_cont.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hO_open.mem_nhds hd0) hR_eq)
  have hR_height_cont : Continuous (fun ut : I × I ↦ haHeight (R ut)) := by
    let F₁ : Set (I × I) := {ut | (b₁ ut.2).1 ^ 2 + (b₁ ut.2).2 ^ 2 ≤ 2 * r * (b₁ ut.2).1}
    let F₂ : Set (I × I) := {ut | 2 * r * (b₁ ut.2).1 ≤ (b₁ ut.2).1 ^ 2 + (b₁ ut.2).2 ^ 2}
    refine continuous_of_closed_cover (isClosed_le (by fun_prop) (by fun_prop))
      (isClosed_le (by fun_prop) (by fun_prop))
      (fun ut ↦ le_total ((b₁ ut.2).1 ^ 2 + (b₁ ut.2).2 ^ 2) (2 * r * (b₁ ut.2).1))
      (g₁ := fun _ ↦ 0) (g₂ := fun ut ↦ ∑ k ∈ Finset.range N, haTent k (R ut))
      continuous_const (by fun_prop) (fun ut hut ↦ ?_) (fun ut hut ↦ ?_)
    · have hut' : (b₁ ut.2).1 ^ 2 + (b₁ ut.2).2 ^ 2 ≤ 2 * r * (b₁ ut.2).1 := hut
      have hR_id : R ut = b₁ ut.2 := by
        dsimp only [R, c]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hut' h, one_smul]
      rw [hR_id, hb₁_height]
    · have hq_out : 2 * r * (R ut).1 ≤ (R ut).1 ^ 2 + (R ut).2 ^ 2 := by
        dsimp only [R, c]; split_ifs with hle
        · simpa using hut
        · have hlt := not_le.mp hle
          have hd_pos : 0 < (b₁ ut.2).1 ^ 2 + (b₁ ut.2).2 ^ 2 :=
            lt_of_le_of_lt (by positivity [haBaseDisk_fst_nonneg (hb₁_disk ut.2)]) hlt
          set α := (1 - (ut.1 : ℝ)) +
            (ut.1 : ℝ) * (2 * r * (b₁ ut.2).1 / ((b₁ ut.2).1 ^ 2 + (b₁ ut.2).2 ^ 2))
          have hα_nn : 0 ≤ α := by
            have := (hc_bounds ut.1 (hb₁_disk ut.2)).1
            simpa [c, ite_eq_right_iff.mpr fun h ↦ absurd h hle] using this
          have hα_ge : 2 * r * (b₁ ut.2).1 / ((b₁ ut.2).1 ^ 2 + (b₁ ut.2).2 ^ 2) ≤ α := by
            dsimp only [α]; nlinarith [ut.1.2.1, ut.1.2.2, (div_le_one hd_pos).mpr hlt.le]
          have hmul2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd_pos).mp hα_ge) hα_nn
          change 2 * r * (α * (b₁ ut.2).1) ≤ (α * (b₁ ut.2).1) ^ 2 + (α * (b₁ ut.2).2) ^ 2
          nlinarith
      rw [haHeight_def, tsum_eq_sum]; intro k hk
      have hk_ge : N ≤ k := by simp only [Finset.mem_range, not_lt] at hk; exact hk
      refine haTent_eq_zero_of_ge ?_; by_contra hlt
      have hdist := (not_le.mp hlt).le
      nlinarith [(haBump_pos_and_parabola hdist).1, haBump_inside_disk hdist,
        haRadius_antitone hk_ge]
  have hcont_G : Continuous (fun ut : I × I ↦ haGraphLift (hR_disk ut)) :=
    continuous_haGraphLift_of_continuous hR_cont hR_disk hR_height_cont
  have hR_end : ∀ (u : I) (t : I), b₁ t = (0, 0) → haGraphLift (hR_disk (u, t)) = haBasepoint := by
    intro u t hbt
    rw [eq_haBasepoint_iff, coe_haGraphLift_zero, coe_haGraphLift_one, Prod.mk.eta]
    simp [R, hbt]
  let β₂ : Path haBasepoint haBasepoint :=
    { toFun := fun t ↦ haGraphLift (hR_disk (1, t))
      continuous_toFun := hcont_G.comp (continuous_const.prodMk continuous_id)
      source' := hR_end 1 0 (by simp [b₁])
      target' := hR_end 1 1 (by simp [b₁]) }
  have hβ₁β₂ : β₁.Homotopic β₂ :=
    path_homotopic_of_map (fun ut ↦ haGraphLift (hR_disk ut)) hcont_G
      (fun t ↦ by
        have h0 : R (0, t) = b₁ t := by dsimp only [R, c]; split_ifs <;> simp
        apply Subtype.ext; ext i; fin_cases i <;> simp [h0, b₁, hβ₁_z t, hb₁_height t])
      (fun _ ↦ rfl) (fun u ↦ hR_end u 0 (by simp [b₁])) (fun u ↦ hR_end u 1 (by simp [b₁]))
  refine ⟨β₂, ?_, (loopToFundamentalGroup_eq_of_homotopic (hββ₁.trans hβ₁β₂)).symm⟩
  rintro _ ⟨t, rfl⟩; refine hball ?_
  rw [Metric.mem_ball, Subtype.dist_eq, coe_haBasepoint, dist_zero_right]
  have hR1 : ((R (1, t)).1 ^ 2 + (R (1, t)).2 ^ 2 ≤ (2 * r) ^ 2) ∧ haHeight (R (1, t)) = 0 := by
    dsimp only [R, c]; split_ifs with hle
    · rw [one_smul]
      have hx_le : (b₁ t).1 ≤ 2 * r := by nlinarith [sq_nonneg ((b₁ t).1 - r), sq_nonneg (b₁ t).2]
      exact ⟨by nlinarith [haBaseDisk_fst_nonneg (hb₁_disk t)], hb₁_height t⟩
    · simp only [Icc.coe_one, sub_self, zero_add, one_mul]
      have hlt := not_le.mp hle
      have hd_pos : 0 < (b₁ t).1 ^ 2 + (b₁ t).2 ^ 2 :=
        lt_of_le_of_lt (by positivity [haBaseDisk_fst_nonneg (hb₁_disk t)]) hlt
      let α₁ := 2 * r * (b₁ t).1 / ((b₁ t).1 ^ 2 + (b₁ t).2 ^ 2)
      let q := α₁ • b₁ t
      have hq_circle : (q.1 - r) ^ 2 + q.2 ^ 2 = r ^ 2 := by
        have hq1 : q.1 = α₁ * (b₁ t).1 := rfl
        have hq2 : q.2 = α₁ * (b₁ t).2 := rfl
        have hd_ne : (b₁ t).1 ^ 2 + (b₁ t).2 ^ 2 ≠ 0 := hd_pos.ne'
        rw [hq1, hq2]; dsimp only [α₁]; field_simp; ring
      have hqx_le : q.1 ≤ 2 * r := by nlinarith [sq_nonneg q.2, hr_pos]
      have hqx_nn : 0 ≤ q.1 := by nlinarith [sq_nonneg q.2, hr_pos]
      have hq_sq : q.1 ^ 2 + q.2 ^ 2 ≤ (2 * r) ^ 2 := by nlinarith [hq_circle]
      exact ⟨hq_sq, haHeight_eq_zero_of_on_circle hq_circle⟩
  have hvec_eq : (β₂ t).1 = haVec (R (1, t)).1 (R (1, t)).2 (haHeight (R (1, t))) := by
    ext i; fin_cases i <;> simp [β₂]
  have hnorm_sq : ‖(β₂ t).1‖ ^ 2 < ε ^ 2 := by
    rw [hvec_eq, norm_sq_haVec, hR1.2]; nlinarith [hR1.1, hr_pos]
  nlinarith [norm_nonneg (β₂ t).1]

/-- `HarmonicArchipelago` is semilocally small-generated (`IsSemilocallySmallGenerated`). -/
theorem isSemilocallySmallGenerated_harmonicArchipelago :
    IsSemilocallySmallGenerated HarmonicArchipelago := by
  rw [isSemilocallySmallGenerated_def]; intro v
  by_cases hv : v = haBasepoint
  · subst hv
    refine ⟨{w : HarmonicArchipelago | w.1 2 < 1},
      isOpen_lt (continuous_haCoord 2) continuous_const, by simp, fun β hβ ↦ ?_⟩
    exact smallLoopSubgroup_le_smallGeneratedSubgroup haBasepoint
      (smallLoop_of_range_height_lt_one fun t ↦ hβ (mem_range_self t))
  · obtain ⟨U, hU_open, hvU, hloops⟩ :=
      semilocallySimplyConnectedAt_iff.mp (semilocallySimplyConnectedAt_of_ne_haBasepoint hv)
    refine ⟨U, hU_open, hvU, fun β hβ ↦ ?_⟩
    rw [loopToFundamentalGroup_eq_of_homotopic (hloops β hβ), loopToFundamentalGroup_refl]
    exact (smallGeneratedSubgroup HarmonicArchipelago v).one_mem

end SmallLoopsHA

/-! ### Nontriviality of petal loops in `HarmonicArchipelago` -/

section PetalNontrivial

private def normalizeToCircle {Z : Type*} [TopologicalSpace Z] (g : Z → ℂ) (hg : Continuous g)
    (h0 : ∀ z, g z ≠ 0) : C(Z, Circle) where
  toFun z := ⟨NormedSpace.normalize (g z),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (h0 z))⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_subtype_val.comp (TauCeti.normalizeToSphere g hg h0).continuous).congr
      fun z ↦ TauCeti.coe_normalizeToSphere_apply g hg h0 z) _

private lemma normalize_ofReal_pos {c : ℝ} (hc : 0 < c) : NormedSpace.normalize (c : ℂ) = 1 := by
  rw [NormedSpace.normalize, Complex.norm_of_nonneg hc.le, Complex.real_smul]
  push_cast; exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne')

private lemma normalize_ofReal_mul_circle {r : ℝ} (hr : 0 < r) (z : Circle) :
    NormedSpace.normalize ((r : ℂ) * (z : ℂ)) = (z : ℂ) := by
  rw [← Complex.real_smul, NormedSpace.normalize_smul_of_pos hr]
  exact NormedSpace.normalize_eq_self_of_norm_eq_one (Circle.norm_coe z)

private lemma windingComplex_ne_zero {c : ℝ} {q : ℝ × ℝ} (hq : q ≠ (c, 0)) :
    ((c - q.1 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I ≠ 0 := by
  intro h0
  have hre : c - q.1 = 0 := by simpa using congrArg Complex.re h0
  have him : q.2 = 0 := by simpa using congrArg Complex.im h0
  exact hq (Prod.ext (by linarith) him)

/-- Every boundary-circle petal loop `haPetalLoop n` represents a nontrivial element of
`FundamentalGroup HarmonicArchipelago haBasepoint`. -/
theorem loopToFundamentalGroup_haPetalLoop_ne_one (n : ℕ) :
    loopToFundamentalGroup (haPetalLoop n) ≠ 1 := by
  intro heq
  rw [← loopToFundamentalGroup_refl haBasepoint, loopToFundamentalGroup_eq_iff] at heq
  obtain ⟨Φ⟩ := heq
  let K : Set (I × I) := {st : I × I | (1 : ℝ) / 2 ≤ (Φ st).1 2}
  have hK_compact : IsCompact K :=
    (isClosed_le continuous_const ((continuous_haCoord 2).comp Φ.continuous)).isCompact
  let f_sq : I × I → ℝ := fun st ↦ ((Φ st).1 0) ^ 2 + ((Φ st).1 1) ^ 2
  have hf_cont : Continuous f_sq :=
    (((continuous_haCoord 0).comp Φ.continuous).pow 2).add
      (((continuous_haCoord 1).comp Φ.continuous).pow 2)
  have hf_pos : ∀ st ∈ K, 0 < f_sq st := by
    intro st hst
    have hne_base : Φ st ≠ haBasepoint := fun hbase ↦ by
      have hz : (Φ st).1 2 = 0 := by simp [hbase]
      linarith [show (1 : ℝ) / 2 ≤ (Φ st).1 2 from hst]
    have hne_orig := mt eq_haBasepoint_iff.mpr hne_base
    by_contra hle
    exact hne_orig (Prod.ext (by nlinarith [sq_nonneg ((Φ st).1 0), sq_nonneg ((Φ st).1 1)])
      (by nlinarith [sq_nonneg ((Φ st).1 0), sq_nonneg ((Φ st).1 1)]))
  obtain ⟨M, hnM, hM_gap⟩ : ∃ M : ℕ, n ≤ M ∧ ∀ st ∈ K, (haGap M) ^ 2 < f_sq st := by
    rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
    · rw [hK_empty]; exact ⟨n, le_rfl, fun _ h ↦ False.elim h⟩
    · obtain ⟨st₀, hst₀K, hmin⟩ := hK_compact.exists_isMinOn hK_ne hf_cont.continuousOn
      have hpos₀ := hf_pos st₀ hst₀K
      obtain ⟨M₀, hM₀⟩ := exists_haGap_lt (Real.sqrt_pos.mpr hpos₀)
      let M := max n M₀
      have hgap_lt := lt_of_le_of_lt (haGap_antitone (le_max_right n M₀)) hM₀
      have hsq_lt : (haGap M) ^ 2 < f_sq st₀ := by
        have h := pow_lt_pow_left₀ hgap_lt (haGap_pos M).le two_ne_zero
        rwa [Real.sq_sqrt hpos₀.le] at h
      exact ⟨M, le_max_left _ _, fun st hst ↦ lt_of_lt_of_le hsq_lt (hmin hst)⟩
  let k := M + 1
  have hk_avoid : ∀ st : I × I, ((Φ st).1 0, (Φ st).1 1) ≠ haBumpCenter k := by
    intro st heq_c
    have hz1 : (Φ st).1 2 = 1 := by
      rw [(harmonicArchipelago_spec (Φ st)).2, heq_c, haHeight_bumpCenter]
    have hgt := hM_gap st (by change (1 : ℝ) / 2 ≤ (Φ st).1 2; linarith)
    have hdist0 : dist (haBumpCenter k) (haBumpCenter k) ≤ haBumpRho k := by
      rw [dist_self]; exact (haBumpRho_pos k).le
    have hlt_gap := (haBump_norm_sq_lt_haGap_of_gt (Nat.lt_succ_self M) hdist0).1
    have hx : (Φ st).1 0 = (haBumpCenter k).1 := congrArg Prod.fst heq_c
    have hy : (Φ st).1 1 = (haBumpCenter k).2 := congrArg Prod.snd heq_c
    dsimp only [f_sq] at hgt; linarith [show ((Φ st).1 0) ^ 2 + ((Φ st).1 1) ^ 2 =
      (haBumpCenter k).1 ^ 2 + (haBumpCenter k).2 ^ 2 by rw [hx, hy]]
  let ck := (haBumpCenter k).1
  have hck_eq : ck = haRadius k + haRadius (k + 1) := haBumpCenter_fst k
  have hck_pos : 0 < ck := by rw [hck_eq]; linarith [haRadius_pos k, haRadius_pos (k + 1)]
  have hck_lt : ck < 2 * haRadius n := by
    have hk_ge : n + 1 ≤ k := Nat.succ_le_succ hnM
    rw [hck_eq]
    linarith [haRadius_antitone hk_ge, haRadius_antitone (hk_ge.trans (Nat.le_succ k)),
      four_mul_haBumpRho_lt n, haBumpRho_pos n]
  let gΦ : I × I → ℂ := fun st ↦ ((ck - (Φ st).1 0 : ℝ) : ℂ) + ((Φ st).1 1 : ℂ) * Complex.I
  have hgΦ_cont : Continuous gΦ := by
    have hc0 := (continuous_haCoord 0).comp Φ.continuous
    have hc1 := (continuous_haCoord 1).comp Φ.continuous
    dsimp only [gΦ]; fun_prop
  have hgΦ_ne : ∀ st : I × I, gΦ st ≠ 0 := fun st ↦
    windingComplex_ne_zero (q := ((Φ st).1 0, (Φ st).1 1)) fun h ↦
      hk_avoid st (by rw [h, hck_eq, haBumpCenter_def])
  let FΦ := normalizeToCircle gΦ hgΦ_cont hgΦ_ne
  have hFΦ_origin : ∀ st : I × I, Φ st = haBasepoint → FΦ st = (1 : Circle) := by
    intro st hbase; apply Circle.ext
    change NormedSpace.normalize (gΦ st) = 1
    rw [show gΦ st = (ck : ℂ) by simp [gΦ, hbase]]; exact normalize_ofReal_pos hck_pos
  let γk : Path (1 : Circle) 1 :=
    { toFun := fun t ↦ FΦ (0, t)
      continuous_toFun := FΦ.continuous.comp (continuous_const.prodMk continuous_id)
      source' := hFΦ_origin (0, 0) (by simp)
      target' := hFΦ_origin (0, 1) (by simp) }
  have hγk_null : γk.Homotopic (Path.refl (1 : Circle)) :=
    path_homotopic_of_map FΦ FΦ.continuous (fun _ ↦ rfl)
      (fun t ↦ hFΦ_origin (1, t) (by simp))
      (fun s ↦ hFΦ_origin (s, 0) ((Φ.prop' s 0 (Or.inl rfl)).trans (haPetalLoop n).source))
      (fun s ↦ hFΦ_origin (s, 1) ((Φ.prop' s 1 (Or.inr rfl)).trans (haPetalLoop n).target))
  let cs : I → ℝ := fun s ↦ (1 - (s : ℝ)) * ck + (s : ℝ) * haRadius n
  have hcs_bounds : ∀ s : I, 0 < cs s ∧ cs s < 2 * haRadius n := by
    intro s
    have hrn_pos := haRadius_pos n
    refine ⟨?_, by dsimp [cs]; nlinarith [s.2.1, s.2.2]⟩
    rcases eq_or_lt_of_le s.2.2 with hs1 | hs_lt
    · dsimp [cs]; rw [hs1]; linarith
    · dsimp [cs]; nlinarith [mul_pos (sub_pos.mpr hs_lt) hck_pos, s.2.1]
  let gShift : I × I → ℂ := fun st ↦
    ((cs st.1 - (haPetalXY n st.2).1 : ℝ) : ℂ) + ((haPetalXY n st.2).2 : ℂ) * Complex.I
  have hgShift_cont : Continuous gShift := by unfold gShift cs haPetalXY; fun_prop
  have hgShift_ne : ∀ st : I × I, gShift st ≠ 0 := fun st ↦
    windingComplex_ne_zero (q := haPetalXY n st.2) fun heq_q ↦ by
      have hon := haPetalXY_on_circle n st.2
      rw [congrArg Prod.fst heq_q, congrArg Prod.snd heq_q] at hon
      obtain ⟨hc_pos, hc_lt⟩ := hcs_bounds st.1; nlinarith
  let FShift := normalizeToCircle gShift hgShift_cont hgShift_ne
  have hShift_end : ∀ (s : I) (t : I), haPetalXY n t = (0, 0) → FShift (s, t) = (1 : Circle) := by
    intro s t hpt; apply Circle.ext
    change NormedSpace.normalize (gShift (s, t)) = 1
    rw [show gShift (s, t) = (cs s : ℂ) by simp [gShift, hpt]]
    exact normalize_ofReal_pos (hcs_bounds s).1
  have hShift_s1 : ∀ t : I, FShift (1, t) = Circle.expLoop t := by
    intro t; apply Circle.ext
    change NormedSpace.normalize (gShift (1, t)) = (Circle.expLoop t : ℂ)
    have hcs1 : cs 1 = haRadius n := by simp [cs]
    have hg_eq : gShift (1, t) = (haRadius n : ℂ) * (Circle.expLoop t : ℂ) := by
      simp only [gShift, hcs1, haPetalXY, Circle.expLoop_apply, Circle.coe_exp, Complex.exp_mul_I]
      push_cast; ring
    rw [hg_eq]; exact normalize_ofReal_mul_circle (haRadius_pos n) (Circle.expLoop t)
  have hγk_exp : γk.Homotopic Circle.expLoop :=
    path_homotopic_of_map FShift FShift.continuous
      (fun t ↦ Circle.ext <| by
        change NormedSpace.normalize (gShift (0, t)) = NormedSpace.normalize (gΦ (0, t))
        simp [gShift, gΦ, cs, haPetalXY])
      hShift_s1 (fun s ↦ hShift_end s 0 (by ext <;> simp [haPetalXY]))
      (fun s ↦ hShift_end s 1 (by ext <;> simp [haPetalXY]))
  have hdeg := Circle.fundamentalGroupMulEquiv_expLoop
  have heq_fg : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop) = 1 := by
    rw [← loopToFundamentalGroup_def,
      loopToFundamentalGroup_eq_of_homotopic (hγk_exp.symm.trans hγk_null),
      loopToFundamentalGroup_refl]
  rw [heq_fg, map_one] at hdeg
  exact Int.one_ne_zero (Multiplicative.ofAdd.injective hdeg.symm)

end PetalNontrivial

/-! ### Discreteness of `π₁^wh` and Section 2 Harmonic Archipelago witness -/

section Section2Witness

/-- If `X` is semilocally simply connected at `x`, then `WhiskerFundamentalGroup X x` carries the
discrete topology. -/
theorem discreteTopology_whiskerFundamentalGroup_of_semilocallySimplyConnectedAt
    {X : Type*} [TopologicalSpace X] {x : X} (hx : SemilocallySimplyConnectedAt x) :
    DiscreteTopology (WhiskerFundamentalGroup X x) := by
  rw [discreteTopology_iff_isOpen_singleton]; intro g
  rw [isOpen_iff_mem_nhds]; intro g' hg'
  rw [mem_singleton_iff.mp hg']
  obtain ⟨U, hU_open, hxU, hloops⟩ := semilocallySimplyConnectedAt_iff.mp hx
  refine Filter.mem_of_superset ((hasBasis_nhds_whiskerGroup_open g).mem_of_mem ⟨hU_open, hxU⟩) ?_
  intro k hk
  obtain ⟨β, hβU, hk_eq⟩ := mem_whiskerGroupBasisSet_iff.mp hk
  rw [loopToFundamentalGroup_eq_of_homotopic (hloops β hβU), loopToFundamentalGroup_refl,
    one_mul] at hk_eq
  exact mem_singleton_iff.mpr (ofWhiskerGroup.injective hk_eq)

private lemma haAnchorXY_mem_haBaseDisk : ((2 : ℝ), (0 : ℝ)) ∈ haBaseDisk := by
  rw [mem_haBaseDisk_iff]; norm_num

/-- Concrete point `(2, 0, haHeight (2, 0))` of `HarmonicArchipelago` away from `haBasepoint` at
which `HarmonicArchipelago` is semilocally simply connected. -/
def haAnchorPoint : HarmonicArchipelago := haGraphLift haAnchorXY_mem_haBaseDisk

theorem haAnchorPoint_ne_haBasepoint : haAnchorPoint ≠ haBasepoint := by
  rw [ne_eq, eq_haBasepoint_iff]; intro h
  have h0 : haAnchorPoint.1 0 = 0 := congrArg Prod.fst h
  simp [haAnchorPoint] at h0

/-- At `haAnchorPoint`, `WhiskerFundamentalGroup HarmonicArchipelago haAnchorPoint` is discrete, so
the trivial subgroup `⊥` is closed in `whiskerGroupTopology`. -/
theorem isClosed_whisker_bot_haAnchorPoint :
    IsClosed[whiskerGroupTopology HarmonicArchipelago haAnchorPoint]
      ((⊥ : Subgroup (FundamentalGroup HarmonicArchipelago haAnchorPoint)) : Set _) := by
  have _ : DiscreteTopology (WhiskerFundamentalGroup HarmonicArchipelago haAnchorPoint) :=
    discreteTopology_whiskerFundamentalGroup_of_semilocallySimplyConnectedAt
      (semilocallySimplyConnectedAt_of_ne_haBasepoint haAnchorPoint_ne_haBasepoint)
  exact isClosed_whiskerGroupTopology_iff.mpr (isClosed_discrete _)

/-- `HarmonicArchipelago` is not homotopically Hausdorff at `haAnchorPoint`, witnessing that the
converse of `isClosed_whisker_of_isHomotopicallyHausdorffRel` fails without `IsHSLTAt`. -/
theorem not_isHomotopicallyHausdorff_haAnchorPoint :
    ¬ IsHomotopicallyHausdorff haAnchorPoint := by
  intro hHH; rw [isHomotopicallyHausdorff_def] at hHH
  let α : Path haAnchorPoint haBasepoint :=
    PathConnectedSpace.somePath haAnchorPoint haBasepoint
  let g₀ : FundamentalGroup HarmonicArchipelago haAnchorPoint :=
    loopToFundamentalGroup ((α.trans (haPetalLoop 0)).trans α.symm)
  have hg₀_ne : g₀ ∉ (⊥ : Subgroup (FundamentalGroup HarmonicArchipelago haAnchorPoint)) := by
    rw [Subgroup.mem_bot]; dsimp only [g₀]
    rw [← fundamentalGroupMulEquivOfPath_symm_loop α (haPetalLoop 0)]
    exact (MulEquiv.map_ne_one_iff _).mpr (loopToFundamentalGroup_haPetalLoop_ne_one 0)
  obtain ⟨U, hU_open, hbaseU, hsep⟩ :=
    (isHomotopicallyHausdorffRel_def _).mp hHH haBasepoint α g₀ hg₀_ne
  obtain ⟨γ, hγU, hγ_eq⟩ := mem_smallLoopSubgroup_iff.mp
    (smallLoop_of_range_height_lt_one (β := haPetalLoop 0) fun _ ↦ by simp)
    U (hU_open.mem_nhds hbaseU)
  apply hsep γ hγU
  rw [inRightCoset_iff, Subgroup.mem_bot]
  have hconj : ((α.trans γ).trans α.symm).Homotopic ((α.trans (haPetalLoop 0)).trans α.symm) :=
    ((Path.Homotopic.refl α).hcomp (loopToFundamentalGroup_eq_iff.mp hγ_eq)).hcomp
      (Path.Homotopic.refl α.symm)
  rw [loopToFundamentalGroup_eq_of_homotopic hconj, inv_mul_cancel]

end Section2Witness

/-! ### Example 3.10: Wedge space `ExampleSpace = S¹ ∨ HA` -/

section Example310

/-- Indexed family of summands (`false ↦ Circle`, `true ↦ HarmonicArchipelago`) for the wedge
space `S¹ ∨ HA`. -/
@[expose, reducible] def exampleSummand : Bool → Type :=
  Bool.rec Circle HarmonicArchipelago

@[expose, instance_reducible] def instTopologicalSpaceExampleSummand :
    ∀ b : Bool, TopologicalSpace (exampleSummand b) :=
  Bool.rec inferInstance inferInstance
attribute [instance] instTopologicalSpaceExampleSummand

instance instT2SpaceExampleSummand : ∀ b : Bool, T2Space (exampleSummand b) :=
  Bool.rec inferInstance inferInstance

instance instPathConnectedSpaceExampleSummand : ∀ b : Bool, PathConnectedSpace (exampleSummand b) :=
  Bool.rec inferInstance inferInstance

instance instLocallyPathConnectedSpaceExampleSummand :
    ∀ b : Bool, LocallyPathConnectedSpace (exampleSummand b) :=
  Bool.rec inferInstance inferInstance

/-- Basepoints `(1 : Circle)` and `haBasepoint` of the summands of `ExampleSpace`. -/
@[expose, reducible] def exampleSummandBase : ∀ b : Bool, exampleSummand b :=
  Bool.rec (1 : Circle) haBasepoint

/-- The wedge-sum space `S¹ ∨ HA` separating `H`-SLT spaces from SLT and semilocally simply
connected spaces. -/
abbrev ExampleSpace : Type := TauCeti.WedgeSum exampleSummandBase

/-- The wedge basepoint of `ExampleSpace = S¹ ∨ HA`. -/
@[expose] def exampleBasepoint : ExampleSpace := TauCeti.WedgeSum.base exampleSummandBase

theorem exampleBasepoint_def : exampleBasepoint = TauCeti.WedgeSum.base exampleSummandBase := by
  rfl

/-- Anchor point `incl true haAnchorPoint` in the `HarmonicArchipelago` summand of `ExampleSpace`
away from the wedge basepoint. -/
@[expose] def exampleAnchorPoint : ExampleSpace :=
  TauCeti.WedgeSum.incl exampleSummandBase true haAnchorPoint

theorem exampleAnchorPoint_def :
    exampleAnchorPoint = TauCeti.WedgeSum.incl exampleSummandBase true haAnchorPoint := by rfl

private lemma locallyPathConnectedSpace_wedgeSum {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, LocallyPathConnectedSpace (X i)]
    {x : ∀ i, X i} (hx : ∀ i, IsClosed ({x i} : Set (X i))) :
    LocallyPathConnectedSpace (TauCeti.WedgeSum x) := by
  refine LocallyPathConnectedSpace.of_bases
    (p := fun w O ↦ w ∈ O ∧ IsOpen O ∧ IsPathConnected O) (s := fun _ O ↦ O)
    (fun w ↦ ?_) (fun _ _ hO ↦ hO.2.2)
  rw [Filter.hasBasis_iff]; intro W
  refine ⟨fun hW ↦ ?_,
    fun ⟨O, ⟨hwO, hO_open, _⟩, hOW⟩ ↦ Filter.mem_of_superset (hO_open.mem_nhds hwO) hOW⟩
  obtain ⟨U₀, hU₀W, hU₀_open, hwU₀⟩ := mem_nhds_iff.mp hW
  have hbase_case : TauCeti.WedgeSum.base x ∈ U₀ →
      ∃ O, (TauCeti.WedgeSum.base x ∈ O ∧ IsOpen O ∧ IsPathConnected O) ∧ O ⊆ W := by
    intro hbaseU₀
    have hx_pre : ∀ i, x i ∈ TauCeti.WedgeSum.incl x i ⁻¹' U₀ := fun i ↦ by
      rw [mem_preimage, TauCeti.WedgeSum.incl_apply_self]; exact hbaseU₀
    let S : ∀ i, Set (X i) := fun i ↦ pathComponentIn (TauCeti.WedgeSum.incl x i ⁻¹' U₀) (x i)
    have hS_open : ∀ i, IsOpen (S i) :=
      fun i ↦ (hU₀_open.preimage (TauCeti.WedgeSum.incl x i).continuous).pathComponentIn (x i)
    have hS_mem : ∀ i, x i ∈ S i := fun i ↦ mem_pathComponentIn_self (hx_pre i)
    have _ : ∀ i, PathConnectedSpace (S i) :=
      fun i ↦ isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_pathComponentIn (hx_pre i))
    let emb := TauCeti.WedgeSum.subtypeVal (x := x) hS_mem
    have hemb : IsOpenEmbedding emb := TauCeti.WedgeSum.isOpenEmbedding_subtypeVal hS_mem hS_open
    refine ⟨range emb, ⟨TauCeti.WedgeSum.base_mem_range_subtypeVal hS_mem, hemb.isOpen_range,
      isPathConnected_range emb.continuous⟩, fun z hz ↦ hU₀W ?_⟩
    obtain ⟨u, rfl⟩ := hz
    induction u using TauCeti.WedgeSum.ind with
    | base => simpa [emb, TauCeti.WedgeSum.subtypeVal_base] using hbaseU₀
    | incl i a =>
      rw [TauCeti.WedgeSum.subtypeVal_incl]
      change a.1 ∈ TauCeti.WedgeSum.incl x i ⁻¹' U₀
      exact pathComponentIn_subset a.2
  induction w using TauCeti.WedgeSum.ind with
  | base => exact hbase_case hwU₀
  | incl i y =>
    by_cases hy : y = x i
    · rw [hy, TauCeti.WedgeSum.incl_apply_self] at hwU₀ ⊢; exact hbase_case hwU₀
    · let V_i : Set (X i) := (TauCeti.WedgeSum.incl x i ⁻¹' U₀) ∩ {x i}ᶜ
      have hVi_open : IsOpen V_i :=
        (hU₀_open.preimage (TauCeti.WedgeSum.incl x i).continuous).inter (hx i).isOpen_compl
      have hyVi : y ∈ V_i := ⟨hwU₀, hy⟩
      let O_i : Set (X i) := pathComponentIn V_i y
      let O : Set (TauCeti.WedgeSum x) := TauCeti.WedgeSum.proj x i ⁻¹' O_i
      have hO_eq_img : O = TauCeti.WedgeSum.incl x i '' O_i := by
        ext z; simp only [O, mem_preimage, mem_image]
        refine ⟨fun hz ↦ ⟨TauCeti.WedgeSum.proj x i z, hz,
          TauCeti.WedgeSum.incl_proj_of_proj_ne (pathComponentIn_subset hz).2⟩, ?_⟩
        rintro ⟨q, hq, rfl⟩; rwa [TauCeti.WedgeSum.proj_incl_self]
      refine ⟨O, ⟨by
          change TauCeti.WedgeSum.proj x i _ ∈ O_i
          rw [TauCeti.WedgeSum.proj_incl_self]; exact mem_pathComponentIn_self hyVi,
        (hVi_open.pathComponentIn y).preimage (TauCeti.WedgeSum.proj x i).continuous, ?_⟩, ?_⟩
      · rw [hO_eq_img]; exact (isPathConnected_pathComponentIn hyVi).image
          (TauCeti.WedgeSum.incl x i).continuous
      · rw [hO_eq_img]; rintro _ ⟨q, hq, rfl⟩; exact hU₀W (pathComponentIn_subset hq).1

instance instLocallyPathConnectedSpaceExampleSpace : LocallyPathConnectedSpace ExampleSpace :=
  locallyPathConnectedSpace_wedgeSum fun _ ↦ isClosed_singleton

/-- `ExampleSpace = S¹ ∨ HA` is semilocally small-generated. -/
theorem isSemilocallySmallGenerated_exampleSpace :
    IsSemilocallySmallGenerated ExampleSpace := by
  rw [isSemilocallySmallGenerated_def]
  have hbase : ∃ U : Set ExampleSpace, IsOpen U ∧ exampleBasepoint ∈ U ∧
      ∀ β : Path exampleBasepoint exampleBasepoint, range β ⊆ U →
        loopToFundamentalGroup β ∈ smallGeneratedSubgroup ExampleSpace exampleBasepoint := by
    let S : ∀ b : Bool, Set (exampleSummand b)
      | false => {z : Circle | z ≠ -1}
      | true => {v : HarmonicArchipelago | v.1 2 < 1}
    have hS_open : ∀ b : Bool, IsOpen (S b)
      | false => isOpen_ne
      | true => isOpen_lt (continuous_haCoord 2) continuous_const
    have hS_mem : ∀ b : Bool, exampleSummandBase b ∈ S b
      | false => (Circle.neg_ne_self 1).symm
      | true => by change (haBasepoint : EuclideanSpace ℝ (Fin 3)) 2 < 1; simp
    let emb := TauCeti.WedgeSum.subtypeVal (x := exampleSummandBase) hS_mem
    have hemb : IsOpenEmbedding emb := TauCeti.WedgeSum.isOpenEmbedding_subtypeVal hS_mem hS_open
    let W : Set ExampleSpace := range emb
    let e : TauCeti.WedgeSum (fun b ↦ (⟨exampleSummandBase b, hS_mem b⟩ : S b)) ≃ₜ W :=
      hemb.isEmbedding.toHomeomorph
    let I₀ := TauCeti.WedgeSum.incl exampleSummandBase false
    let I₁ := TauCeti.WedgeSum.incl exampleSummandBase true
    let P₁ := TauCeti.WedgeSum.proj exampleSummandBase true
    let f_summand : ∀ b : Bool, C(I × S b, ExampleSpace)
      | false => ⟨fun p ↦ I₀ (TauCeti.circleChordHomotopy p).1,
          I₀.continuous.comp (continuous_subtype_val.comp TauCeti.circleChordHomotopy.continuous)⟩
      | true => ⟨fun p ↦ I₁ p.2.1, I₁.continuous.comp (continuous_subtype_val.comp continuous_snd)⟩
    have hf_base : ∀ (b : Bool) (s : I),
        f_summand b (s, ⟨exampleSummandBase b, hS_mem b⟩) =
          (ContinuousMap.const I exampleBasepoint) s := by
      intro b s; cases b with
      | false =>
        change I₀ (TauCeti.circleChordHomotopy (s, ⟨1, hS_mem false⟩)).1 = exampleBasepoint
        have hc1 : (TauCeti.circleChordHomotopy (s, ⟨1, hS_mem false⟩)).1 = (1 : Circle) :=
          Circle.ext (by simp [NormedSpace.normalize_eq_self_of_norm_eq_one (norm_one (α := ℂ))])
        rw [hc1]; exact TauCeti.WedgeSum.incl_apply_self false
      | true => exact TauCeti.WedgeSum.incl_apply_self true
    let H_wedge : C(I × TauCeti.WedgeSum (fun b ↦ (⟨exampleSummandBase b, hS_mem b⟩ : S b)),
        ExampleSpace) :=
      TauCeti.WedgeSum.liftProd f_summand (ContinuousMap.const I exampleBasepoint) hf_base
    have hH_zero : ∀ u, H_wedge (0, u) = emb u := by
      intro u; induction u using TauCeti.WedgeSum.ind with
      | base =>
        simp [H_wedge, emb, exampleBasepoint_def, TauCeti.WedgeSum.liftProd_base,
          TauCeti.WedgeSum.subtypeVal_base]
      | incl b a =>
        dsimp only [H_wedge, emb]
        rw [TauCeti.WedgeSum.liftProd_incl, TauCeti.WedgeSum.subtypeVal_incl]
        cases b with
        | false =>
          change I₀ (TauCeti.circleChordHomotopy (0, a)).1 = I₀ a.1
          have h0a : (TauCeti.circleChordHomotopy (0, a)).1 = a.1 :=
            congrArg Subtype.val (TauCeti.circleChordHomotopy.map_zero_left a)
          rw [h0a]
        | true => rfl
    have hH_one : ∀ u, H_wedge (1, u) = I₁ (P₁ (emb u)) := by
      intro u; induction u using TauCeti.WedgeSum.ind with
      | base =>
        simp [H_wedge, emb, I₁, P₁, exampleBasepoint_def, TauCeti.WedgeSum.liftProd_base,
          TauCeti.WedgeSum.subtypeVal_base, TauCeti.WedgeSum.proj_base,
          TauCeti.WedgeSum.incl_apply_self]
      | incl b a =>
        dsimp only [H_wedge, emb]
        rw [TauCeti.WedgeSum.liftProd_incl, TauCeti.WedgeSum.subtypeVal_incl]
        cases b with
        | false =>
          change I₀ (TauCeti.circleChordHomotopy (1, a)).1 = I₁ (P₁ (I₀ a.1))
          have h1a : (TauCeti.circleChordHomotopy (1, a)).1 = (1 : Circle) :=
            congrArg Subtype.val (TauCeti.circleChordHomotopy.map_one_left a)
          rw [h1a]
          simp [I₀, I₁, P₁, TauCeti.WedgeSum.proj_incl_of_ne Bool.false_ne_true,
            TauCeti.WedgeSum.incl_apply_self]
        | true =>
          change I₁ a.1 = I₁ (P₁ (I₁ a.1))
          simp [I₁, P₁]
    have hP₁_lt : ∀ u, (P₁ (emb u)).1 2 < 1 := by
      intro u; induction u using TauCeti.WedgeSum.ind with
      | base =>
        rw [TauCeti.WedgeSum.subtypeVal_base, TauCeti.WedgeSum.proj_base]
        change (haBasepoint : EuclideanSpace ℝ (Fin 3)) 2 < 1; simp
      | incl b a => cases b with
        | false =>
          rw [TauCeti.WedgeSum.subtypeVal_incl, TauCeti.WedgeSum.proj_incl_of_ne Bool.false_ne_true]
          change (haBasepoint : EuclideanSpace ℝ (Fin 3)) 2 < 1; simp
        | true =>
          rw [TauCeti.WedgeSum.subtypeVal_incl, TauCeti.WedgeSum.proj_incl_self]; exact a.2
    have hbase_mem : exampleBasepoint ∈ W := TauCeti.WedgeSum.base_mem_range_subtypeVal hS_mem
    refine ⟨W, hemb.isOpen_range, hbase_mem, fun β hβW ↦ ?_⟩
    let w₀ : W := ⟨exampleBasepoint, hbase_mem⟩
    let βW : Path w₀ w₀ := β.codRestrict fun t ↦ hβW (mem_range_self t)
    have he_base : e.symm w₀ = TauCeti.WedgeSum.base _ := by
      apply e.injective; rw [e.apply_symm_apply]
      exact Subtype.ext (TauCeti.WedgeSum.subtypeVal_base (hS := hS_mem)).symm
    let β_sub : Path (TauCeti.WedgeSum.base _) (TauCeti.WedgeSum.base _) :=
      (βW.map e.symm.continuous).cast he_base.symm he_base.symm
    have hemb_β : ∀ t : I, emb (β_sub t) = β t := by
      intro t
      have h1 : β_sub t = e.symm (βW t) := rfl
      have h2 : e (e.symm (βW t)) = βW t := e.apply_symm_apply (βW t)
      have h3 : (e (β_sub t)).1 = emb (β_sub t) := rfl
      rw [← h3, h1, h2]
      exact Path.codRestrict_coe (x := w₀) (y := w₀) β _ t
    have hP₁_base : P₁ exampleBasepoint = haBasepoint :=
      TauCeti.WedgeSum.proj_base (x := exampleSummandBase) true
    have hI₁_base : I₁ haBasepoint = exampleBasepoint :=
      TauCeti.WedgeSum.incl_apply_self (x := exampleSummandBase) true
    let γ_ha : Path haBasepoint haBasepoint :=
      (β.map P₁.continuous).cast hP₁_base.symm hP₁_base.symm
    let γ_in : Path exampleBasepoint exampleBasepoint :=
      (γ_ha.map I₁.continuous).cast hI₁_base.symm hI₁_base.symm
    have hβ_hom : β.Homotopic γ_in :=
      path_homotopic_of_map (fun st ↦ H_wedge (st.1, β_sub st.2))
        (H_wedge.continuous.comp (continuous_fst.prodMk (β_sub.continuous.comp continuous_snd)))
        (fun t ↦ (hH_zero (β_sub t)).trans (hemb_β t))
        (fun t ↦ by rw [hH_one (β_sub t), hemb_β t]; rfl)
        (fun s ↦ by rw [β_sub.source]; exact TauCeti.WedgeSum.liftProd_base _ _ _ s)
        (fun s ↦ by rw [β_sub.target]; exact TauCeti.WedgeSum.liftProd_base _ _ _ s)
    have hγ_ha_small : loopToFundamentalGroup γ_ha ∈
        smallLoopSubgroup HarmonicArchipelago haBasepoint :=
      smallLoop_of_range_height_lt_one fun t ↦ by
        change (P₁ (β t)).1 2 < 1; rw [← hemb_β t]; exact hP₁_lt (β_sub t)
    have hpush := mapOfEq_mem_smallLoopSubgroup I₁ hI₁_base hγ_ha_small
    rw [mapOfEq_loopToFundamentalGroup_cast] at hpush
    rw [loopToFundamentalGroup_eq_of_homotopic hβ_hom]
    exact smallLoopSubgroup_le_smallGeneratedSubgroup exampleBasepoint hpush
  intro w; induction w using TauCeti.WedgeSum.ind with
  | base => exact hbase
  | incl b y =>
    by_cases hy : y = exampleSummandBase b
    · rw [hy, TauCeti.WedgeSum.incl_apply_self]; exact hbase
    · have hslsc : SemilocallySimplyConnectedAt
          (TauCeti.WedgeSum.incl exampleSummandBase b y) := by
        cases b with
        | false =>
          exact TauCeti.WedgeSum.semilocallySimplyConnectedAt_incl isClosed_singleton hy
            (TauCeti.SemilocallySimplyConnectedSpace.semilocallySimplyConnectedAt y)
        | true =>
          exact TauCeti.WedgeSum.semilocallySimplyConnectedAt_incl isClosed_singleton hy
            (semilocallySimplyConnectedAt_of_ne_haBasepoint hy)
      obtain ⟨U, hU_open, hwU, hloops⟩ := semilocallySimplyConnectedAt_iff.mp hslsc
      refine ⟨U, hU_open, hwU, fun β hβ ↦ ?_⟩
      rw [loopToFundamentalGroup_eq_of_homotopic (hloops β hβ), loopToFundamentalGroup_refl]
      exact (smallGeneratedSubgroup ExampleSpace _).one_mem

/-- At every basepoint `x₀ : ExampleSpace`, `smallGeneratedSubgroup ExampleSpace x₀` is an open
subgroup of `qtopTopology ExampleSpace x₀`. -/
theorem isOpen_qtop_smallGeneratedSubgroup_exampleSpace (x₀ : ExampleSpace) :
    IsOpen[qtopTopology ExampleSpace x₀]
      (smallGeneratedSubgroup ExampleSpace x₀ : Set (FundamentalGroup ExampleSpace x₀)) :=
  isOpen_qtop_smallGeneratedSubgroup isSemilocallySmallGenerated_exampleSpace x₀

/-- `ExampleSpace` is a `smallGeneratedSubgroup ExampleSpace x₀`-SLT space at every basepoint
`x₀`. -/
theorem isHSLTSpace_exampleSpace_smallGeneratedSubgroup (x₀ : ExampleSpace) :
    IsHSLTSpace x₀ (smallGeneratedSubgroup ExampleSpace x₀) :=
  isHSLTSpace_of_isOpen_qtop (isOpen_qtop_smallGeneratedSubgroup_exampleSpace x₀)

private def exampleCircleLoop : Path exampleBasepoint exampleBasepoint :=
  (Circle.expLoop.map (TauCeti.WedgeSum.incl exampleSummandBase false).continuous).cast
    (TauCeti.WedgeSum.incl_apply_self false).symm (TauCeti.WedgeSum.incl_apply_self false).symm

private lemma loopToFundamentalGroup_expLoop_ne_one :
    loopToFundamentalGroup Circle.expLoop ≠ 1 := by
  intro h1
  have hdeg := Circle.fundamentalGroupMulEquiv_expLoop
  rw [← loopToFundamentalGroup_def, h1, map_one] at hdeg
  exact Int.one_ne_zero (Multiplicative.ofAdd.injective hdeg.symm)

/-- `smallGeneratedSubgroup ExampleSpace exampleBasepoint` is a proper subgroup (`≠ ⊤`) of
`FundamentalGroup ExampleSpace exampleBasepoint`. -/
theorem smallGeneratedSubgroup_exampleSpace_ne_top :
    smallGeneratedSubgroup ExampleSpace exampleBasepoint ≠ ⊤ := by
  intro htop
  let P₀ := TauCeti.WedgeSum.proj exampleSummandBase false
  have hP₀ : P₀ exampleBasepoint = (1 : Circle) :=
    TauCeti.WedgeSum.proj_base (x := exampleSummandBase) false
  have hle := smallGeneratedSubgroup_le_ker_mapOfEq
    (fun z : Circle ↦ TauCeti.SemilocallySimplyConnectedSpace.semilocallySimplyConnectedAt z)
    P₀ hP₀
  have hker : FundamentalGroup.mapOfEq P₀ hP₀ (loopToFundamentalGroup exampleCircleLoop) = 1 :=
    hle (htop ▸ Subgroup.mem_top _)
  rw [mapOfEq_loopToFundamentalGroup_cast] at hker
  have hpath_eq : (exampleCircleLoop.map P₀.continuous).cast hP₀.symm hP₀.symm = Circle.expLoop :=
    Path.ext (funext fun t ↦
      TauCeti.WedgeSum.proj_incl_self (x := exampleSummandBase) false (Circle.expLoop t))
  rw [hpath_eq] at hker; exact loopToFundamentalGroup_expLoop_ne_one hker

/-- `smallGeneratedSubgroup ExampleSpace exampleBasepoint` is nontrivial (`≠ ⊥`). -/
theorem smallGeneratedSubgroup_exampleSpace_ne_bot :
    smallGeneratedSubgroup ExampleSpace exampleBasepoint ≠ ⊥ := by
  intro hbot
  let I₁ := TauCeti.WedgeSum.incl exampleSummandBase true
  let P₁ := TauCeti.WedgeSum.proj exampleSummandBase true
  have hI₁ : I₁ haBasepoint = exampleBasepoint :=
    TauCeti.WedgeSum.incl_apply_self (x := exampleSummandBase) true
  have hP₁ : P₁ exampleBasepoint = haBasepoint :=
    TauCeti.WedgeSum.proj_base (x := exampleSummandBase) true
  have hpush := mapOfEq_mem_smallLoopSubgroup I₁ hI₁
    (smallLoop_of_range_height_lt_one (β := haPetalLoop 0) fun _ ↦ by simp)
  have hsg := smallLoopSubgroup_le_smallGeneratedSubgroup exampleBasepoint hpush
  rw [hbot, Subgroup.mem_bot, mapOfEq_loopToFundamentalGroup_cast] at hsg
  have hproj := congrArg (FundamentalGroup.mapOfEq P₁ hP₁) hsg
  rw [map_one, mapOfEq_loopToFundamentalGroup_cast] at hproj
  have hpath_eq : (((((haPetalLoop 0).map I₁.continuous).cast hI₁.symm hI₁.symm).map
      P₁.continuous).cast hP₁.symm hP₁.symm) = haPetalLoop 0 :=
    Path.ext (funext fun t ↦
      TauCeti.WedgeSum.proj_incl_self (x := exampleSummandBase) true (haPetalLoop 0 t))
  rw [hpath_eq] at hproj; exact loopToFundamentalGroup_haPetalLoop_ne_one 0 hproj

/-- `ExampleSpace` is semilocally simply connected at `exampleAnchorPoint`. -/
theorem semilocallySimplyConnectedAt_exampleAnchorPoint :
    SemilocallySimplyConnectedAt exampleAnchorPoint :=
  TauCeti.WedgeSum.semilocallySimplyConnectedAt_incl isClosed_singleton haAnchorPoint_ne_haBasepoint
    (semilocallySimplyConnectedAt_of_ne_haBasepoint haAnchorPoint_ne_haBasepoint)

/-- `ExampleSpace = S¹ ∨ HA` is not a small loop transfer (`IsSLTSpace`) space. -/
theorem not_isSLTSpace_exampleSpace : ¬ IsSLTSpace ExampleSpace := by
  intro hSLT
  obtain ⟨U, hU_open, hx₁U, hU_null⟩ :=
    semilocallySimplyConnectedAt_iff.mp semilocallySimplyConnectedAt_exampleAnchorPoint
  let I₁ := TauCeti.WedgeSum.incl exampleSummandBase true
  let P₁ := TauCeti.WedgeSum.proj exampleSummandBase true
  have hI₁ : I₁ haBasepoint = exampleBasepoint :=
    TauCeti.WedgeSum.incl_apply_self (x := exampleSummandBase) true
  let α₀ : Path haAnchorPoint haBasepoint :=
    PathConnectedSpace.somePath haAnchorPoint haBasepoint
  let α : Path exampleAnchorPoint exampleBasepoint := (α₀.map I₁.continuous).cast rfl hI₁.symm
  obtain ⟨V, hV_open, hbaseV, htransfer⟩ :=
    isSLTAt_iff_open.mp (isSLTSpace_def.mp hSLT exampleAnchorPoint) α hU_open hx₁U
  have hpreV : I₁ ⁻¹' V ∈ 𝓝 haBasepoint :=
    I₁.continuous.continuousAt.preimage_mem_nhds (hI₁.symm ▸ hV_open.mem_nhds hbaseV)
  obtain ⟨ω, hωV, hω_eq⟩ := mem_smallLoopSubgroup_iff.mp
    (smallLoop_of_range_height_lt_one (β := haPetalLoop 0) fun _ ↦ by simp) (I₁ ⁻¹' V) hpreV
  let β : Path exampleBasepoint exampleBasepoint := (ω.map I₁.continuous).cast hI₁.symm hI₁.symm
  obtain ⟨γ, hγU, hconj_γ⟩ := htransfer β (by rintro _ ⟨t, rfl⟩; exact hωV (mem_range_self t))
  have hP₁_x₁ : P₁ exampleAnchorPoint = haAnchorPoint :=
    TauCeti.WedgeSum.proj_incl_self (x := exampleSummandBase) true haAnchorPoint
  have hmap_eq := congrArg (FundamentalGroup.mapOfEq P₁ hP₁_x₁)
    (loopToFundamentalGroup_eq_of_homotopic (hconj_γ.trans (hU_null γ hγU)))
  rw [loopToFundamentalGroup_refl, map_one, mapOfEq_loopToFundamentalGroup_cast] at hmap_eq
  have hP₁_α : ∀ u : I, P₁ (α u) = α₀ u := fun u ↦
    TauCeti.WedgeSum.proj_incl_self (x := exampleSummandBase) true (α₀ u)
  have hP₁_β : ∀ u : I, P₁ (β u) = ω u := fun u ↦
    TauCeti.WedgeSum.proj_incl_self (x := exampleSummandBase) true (ω u)
  have hpath_eq : ((((α.trans β).trans α.symm).map P₁.continuous).cast
      hP₁_x₁.symm hP₁_x₁.symm) = (α₀.trans ω).trans α₀.symm := by
    refine Path.ext (funext fun t ↦ ?_)
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
    split_ifs <;> simp [hP₁_α, hP₁_β]
  rw [hpath_eq, ← fundamentalGroupMulEquivOfPath_symm_loop, hω_eq] at hmap_eq
  exact loopToFundamentalGroup_haPetalLoop_ne_one 0 ((MulEquiv.map_eq_one_iff _).mp hmap_eq)

/-- `ExampleSpace = S¹ ∨ HA` is not semilocally simply connected. -/
theorem not_semilocallySimplyConnectedSpace_exampleSpace :
    ¬ TauCeti.SemilocallySimplyConnectedSpace ExampleSpace :=
  fun h ↦ not_isSLTSpace_exampleSpace (@isSLTSpace_of_semilocallySimplyConnectedSpace _ _ h)

/-- Combined statement of Example 3.10: `ExampleSpace = S¹ ∨ HA` is path-connected, locally
path-connected, and `H`-SLT for the proper nontrivial `qtop`-open normal subgroup
`H = smallGeneratedSubgroup ExampleSpace exampleBasepoint`, while neither SLT nor semilocally
simply connected. -/
theorem example310_separates_isHSLTSpace_from_isSLTSpace :
    let H := smallGeneratedSubgroup ExampleSpace exampleBasepoint
    PathConnectedSpace ExampleSpace ∧
    LocallyPathConnectedSpace ExampleSpace ∧
    H ≠ ⊤ ∧
    H ≠ ⊥ ∧
    IsOpen[qtopTopology ExampleSpace exampleBasepoint]
      (H : Set (FundamentalGroup ExampleSpace exampleBasepoint)) ∧
    IsHSLTSpace exampleBasepoint H ∧
    ¬ IsSLTSpace ExampleSpace ∧
    ¬ TauCeti.SemilocallySimplyConnectedSpace ExampleSpace :=
  ⟨inferInstance, inferInstance, smallGeneratedSubgroup_exampleSpace_ne_top,
    smallGeneratedSubgroup_exampleSpace_ne_bot,
    isOpen_qtop_smallGeneratedSubgroup_exampleSpace exampleBasepoint,
    isHSLTSpace_exampleSpace_smallGeneratedSubgroup exampleBasepoint,
    not_isSLTSpace_exampleSpace,
    not_semilocallySimplyConnectedSpace_exampleSpace⟩

end Example310

/-! ### Counterexample to Corollary 3.3 without right `H`-saturation -/

section Corollary33Counterexample

/-- Concrete counterexample to the unsaturated open-subset comparison in Corollary 3.3: at
`exampleAnchorPoint : ExampleSpace`, `H = smallGeneratedSubgroup ExampleSpace exampleAnchorPoint`
is normal, `ExampleSpace` is path-connected, locally path-connected, and `H`-SLT at
`exampleAnchorPoint`, yet there exists a subset `U ⊆ FundamentalGroup ExampleSpace
exampleAnchorPoint` containing `H` that is open in `whiskerGroupTopology` and not open in
`qtopTopology`. -/
theorem exampleSpace_counterexample_cor33 :
    let H := smallGeneratedSubgroup ExampleSpace exampleAnchorPoint
    PathConnectedSpace ExampleSpace ∧
    LocallyPathConnectedSpace ExampleSpace ∧
    H.Normal ∧
    IsHSLTAt exampleAnchorPoint H ∧
    DiscreteTopology (WhiskerFundamentalGroup ExampleSpace exampleAnchorPoint) ∧
    ∃ U : Set (FundamentalGroup ExampleSpace exampleAnchorPoint),
      (H : Set (FundamentalGroup ExampleSpace exampleAnchorPoint)) ⊆ U ∧
      IsOpen[whiskerGroupTopology ExampleSpace exampleAnchorPoint] U ∧
      ¬ IsOpen[qtopTopology ExampleSpace exampleAnchorPoint] U := by
  let H := smallGeneratedSubgroup ExampleSpace exampleAnchorPoint
  have hSLT : IsHSLTAt exampleAnchorPoint H :=
    (isHSLTSpace_exampleSpace_smallGeneratedSubgroup exampleAnchorPoint).isHSLTAt_basepoint
  have hdisc : DiscreteTopology (WhiskerFundamentalGroup ExampleSpace exampleAnchorPoint) :=
    discreteTopology_whiskerFundamentalGroup_of_semilocallySimplyConnectedAt
      semilocallySimplyConnectedAt_exampleAnchorPoint
  let I₁ := TauCeti.WedgeSum.incl exampleSummandBase true
  let P₀ := TauCeti.WedgeSum.proj exampleSummandBase false
  have hI₁ : I₁ haBasepoint = exampleBasepoint :=
    TauCeti.WedgeSum.incl_apply_self (x := exampleSummandBase) true
  have hP₀_x₁ : P₀ exampleAnchorPoint = (1 : Circle) :=
    TauCeti.WedgeSum.proj_incl_of_ne (x := exampleSummandBase) Bool.false_ne_true.symm haAnchorPoint
  let α₀ : Path haAnchorPoint haBasepoint :=
    PathConnectedSpace.somePath haAnchorPoint haBasepoint
  let α : Path exampleAnchorPoint exampleBasepoint := (α₀.map I₁.continuous).cast rfl hI₁.symm
  let γ₀ : Path exampleAnchorPoint exampleAnchorPoint := (α.trans exampleCircleLoop).trans α.symm
  let g₀ : FundamentalGroup ExampleSpace exampleAnchorPoint := loopToFundamentalGroup γ₀
  have hg₀_not_mem : g₀ ∉ H := by
    intro hg₀H
    have hker : FundamentalGroup.mapOfEq P₀ hP₀_x₁ g₀ = 1 :=
      smallGeneratedSubgroup_le_ker_mapOfEq
        (fun z : Circle ↦ TauCeti.SemilocallySimplyConnectedSpace.semilocallySimplyConnectedAt z)
        P₀ hP₀_x₁ hg₀H
    rw [mapOfEq_loopToFundamentalGroup_cast] at hker
    have hP₀_α : ∀ u : I, P₀ (α u) = (1 : Circle) := fun u ↦
      TauCeti.WedgeSum.proj_incl_of_ne (x := exampleSummandBase) Bool.false_ne_true.symm (α₀ u)
    have hP₀_c : ∀ u : I, P₀ (exampleCircleLoop u) = Circle.expLoop u := fun u ↦
      TauCeti.WedgeSum.proj_incl_self (x := exampleSummandBase) false (Circle.expLoop u)
    have hpath_eq : (γ₀.map P₀.continuous).cast hP₀_x₁.symm hP₀_x₁.symm =
        ((Path.refl (1 : Circle)).trans Circle.expLoop).trans (Path.refl (1 : Circle)).symm := by
      refine Path.ext (funext fun t ↦ ?_)
      simp only [γ₀, Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply,
        Path.symm_apply, Path.refl_apply]
      split_ifs <;> simp [hP₀_α, hP₀_c]
    have hrefl_hom : (((Path.refl (1 : Circle)).trans Circle.expLoop).trans
        (Path.refl (1 : Circle)).symm).Homotopic Circle.expLoop :=
      Path.Homotopic.Quotient.exact (by simp)
    rw [hpath_eq, loopToFundamentalGroup_eq_of_homotopic hrefl_hom] at hker
    exact loopToFundamentalGroup_expLoop_ne_one hker
  let U : Set (FundamentalGroup ExampleSpace exampleAnchorPoint) := (H : Set _) ∪ {g₀}
  refine ⟨inferInstance, inferInstance, inferInstance, hSLT, hdisc, U, subset_union_left,
    isOpen_whiskerGroupTopology_iff.mpr (@isOpen_discrete _ _ hdisc _), ?_⟩
  intro hU_qt
  have hH_qt : IsOpen[qtopTopology ExampleSpace exampleAnchorPoint]
      (H : Set (FundamentalGroup ExampleSpace exampleAnchorPoint)) :=
    isOpen_qtop_smallGeneratedSubgroup_exampleSpace exampleAnchorPoint
  have hO₁ : IsOpen (loopToFundamentalGroup ⁻¹' (H : Set _)) :=
    (isOpen_qtopTopology_iff (X := ExampleSpace) (x₀ := exampleAnchorPoint)).mp hH_qt
  have hO₂ : IsOpen ((fun β : LoopSpace exampleAnchorPoint ↦ β.trans γ₀) ⁻¹'
      (loopToFundamentalGroup ⁻¹' U)) :=
    ((isOpen_qtopTopology_iff (X := ExampleSpace) (x₀ := exampleAnchorPoint)).mp hU_qt).preimage
      (by fun_prop)
  have hbot_eq : loopToFundamentalGroup ⁻¹'
      ((⊥ : Subgroup (FundamentalGroup ExampleSpace exampleAnchorPoint)) : Set _) =
      (loopToFundamentalGroup ⁻¹' (H : Set _)) ∩
        ((fun β : LoopSpace exampleAnchorPoint ↦ β.trans γ₀) ⁻¹'
          (loopToFundamentalGroup ⁻¹' U)) := by
    ext β
    simp only [mem_preimage, SetLike.mem_coe, Subgroup.mem_bot, mem_inter_iff, U, mem_union,
      mem_singleton_iff, loopToFundamentalGroup_trans]
    refine ⟨fun h1 ↦ ⟨h1 ▸ H.one_mem, Or.inr (by rw [h1, mul_one])⟩, ?_⟩
    rintro ⟨hbH, hmulH | hmul_eq⟩
    · exfalso
      have hg₀_in := H.mul_mem hmulH (H.inv_mem hbH)
      rw [mul_inv_cancel_right] at hg₀_in; exact hg₀_not_mem hg₀_in
    · simpa [g₀, inv_mul_cancel_left] using congrArg (g₀⁻¹ * ·) hmul_eq
  have hbot_qt : IsOpen[qtopTopology ExampleSpace exampleAnchorPoint]
      ((⊥ : Subgroup (FundamentalGroup ExampleSpace exampleAnchorPoint)) : Set _) := by
    rw [isOpen_qtopTopology_iff, hbot_eq]; exact hO₁.inter hO₂
  exact not_isSLTSpace_exampleSpace
    ((isSLTSpace_iff_isHSLTSpace_bot exampleAnchorPoint).mpr (isHSLTSpace_of_isOpen_qtop hbot_qt))

end Corollary33Counterexample

end Papers.arxiv_1704_07408
