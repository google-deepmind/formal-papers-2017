module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Z. Pashaei, B. Mashayekhy, H. Torabi, M.
   Abdullahi Rashid, "Small Loop Transfer Spaces with Respect to Subgroups of Fundamental
   Groups", arXiv:1704.07408, https://arxiv.org/abs/1704.07408. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.SubgroupQuotient

/-!
# Endpoint Spaces and Whisker and Compact-Open Topologies

For a pointed space `(X, x₀)` and a subgroup `H ≤ FundamentalGroup X x₀`, this module constructs the
`H`-equivalence quotient of based paths (`EndpointQuotient x₀ H`), equips it with the compact-open
quotient topology (`TopEndpointSpace x₀ H`) and Spanier's whisker topology
(`WhiskerEndpointSpace x₀ H`), and identifies its fibers with coset spaces of
`QTopFundamentalGroup X x₀` and `WhiskerFundamentalGroup X x₀` under standard Lean axioms.

## Main declarations

* `StrictPartition`, `gluedPathOnPartition`, `loopOfPair`, `inRightCoset`, `simH`,
  `EndpointQuotient`.
* `TopEndpointSpace`, `topEndpointSpaceHomeomorphSubgroupQuotient`, `WhiskerEndpointSpace`,
  `whiskerLiftPath`, `whiskerTopology_le_topTopology`, `whiskerTopology_eq_topTopology_iff`.
* `WhiskerFiber`, `TopFiber`, `QTopFundamentalGroup`, `WhiskerFundamentalGroup`,
  `whiskerQuotientHomeomorphFiber`, `wellDefined_fiberConcat_iff_normal`.

## Source correspondence

* Section 1 (`main.tex`, lines 215–240) and Section 2 (lines 282–288).
-/

public section
noncomputable section
open scoped unitInterval
open Set Filter Topology CategoryTheory
namespace Papers.arxiv_1704_07408

/-! ### Strictly increasing partitions and piecewise path gluing -/
/-- A strictly increasing partition `0 = t₀ < t₁ < ⋯ < tₙ = 1` of the unit interval. -/
structure StrictPartition (n : ℕ) where
  /-- The partition vertices in `I`. -/
  t : Fin (n + 1) → I
  /-- The partition vertices are strictly increasing. -/
  strict_mono : StrictMono t
  /-- The initial vertex is `0`. -/
  t_zero : t 0 = 0
  /-- The terminal vertex is `1`. -/
  t_last : t (Fin.last n) = 1
namespace StrictPartition
attribute [simp] t_zero t_last
instance instIsEmptyZero : IsEmpty (StrictPartition 0) :=
  ⟨fun p ↦ zero_ne_one (p.t_zero.symm.trans p.t_last)⟩
theorem pos {n : ℕ} (part : StrictPartition n) : 0 < n :=
  Nat.pos_of_ne_zero fun h ↦ isEmptyElim (h ▸ part)
theorem t_castSucc_lt_succ {n : ℕ} (part : StrictPartition n) (i : Fin n) :
    part.t i.castSucc < part.t i.succ := part.strict_mono i.castSucc_lt_succ
theorem t_castSucc_le_succ {n : ℕ} (part : StrictPartition n) (i : Fin n) :
    part.t i.castSucc ≤ part.t i.succ := (part.t_castSucc_lt_succ i).le
end StrictPartition

section GluedPath
variable {X : Type*} [TopologicalSpace X]
private def gluedRealAux : ∀ (m : ℕ), (Fin (m + 2) → ℝ) → (x : Fin (m + 2) → X) →
      (∀ i : Fin (m + 1), Path (x i.castSucc) (x i.succ)) → ℝ → X
  | 0, t, _, seg, u => (seg 0).extend ((u - t 0) / (t 1 - t 0))
  | m + 1, t, x, seg, u =>
    let tPrev := t (Fin.castSucc (Fin.last (m + 1)))
    if u ≤ tPrev then
      gluedRealAux m (t ∘ Fin.castSucc) (x ∘ Fin.castSucc) (fun i ↦ seg i.castSucc) u
    else (seg (Fin.last (m + 1))).extend ((u - tPrev) / (t (Fin.last (m + 2)) - tPrev))
private lemma gluedRealAux_apply_last :
    ∀ (m : ℕ) (t : Fin (m + 2) → ℝ), StrictMono t → ∀ (x : Fin (m + 2) → X)
      (seg : ∀ i : Fin (m + 1), Path (x i.castSucc) (x i.succ)),
      gluedRealAux m t x seg (t (Fin.last (m + 1))) = x (Fin.last (m + 1))
  | 0, t, ht, _, _ => by
    dsimp [gluedRealAux]
    rw [div_self (sub_ne_zero.mpr (ht (by decide : (0 : Fin 2) < 1)).ne'), Path.extend_one]
  | m + 1, t, ht, _, _ => by
    dsimp [gluedRealAux]
    have hlt : t (Fin.last (m + 1)).castSucc < t (Fin.last (m + 2)) :=
      ht (Fin.last (m + 1)).castSucc_lt_succ
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge,
      div_self (sub_ne_zero.mpr hlt.ne'), Path.extend_one]
private lemma gluedRealAux_apply_mem_Icc :
    ∀ (m : ℕ) (t : Fin (m + 2) → ℝ), StrictMono t → ∀ (x : Fin (m + 2) → X)
      (seg : ∀ i : Fin (m + 1), Path (x i.castSucc) (x i.succ)) (i : Fin (m + 1)) {u : ℝ},
      u ∈ Icc (t i.castSucc) (t i.succ) →
      gluedRealAux m t x seg u = (seg i).extend ((u - t i.castSucc) / (t i.succ - t i.castSucc))
  | 0, _, _, _, _, i, _, _ => by fin_cases i; rfl
  | m + 1, t, ht, x, seg, i, u, hu => by
    revert hu; refine Fin.lastCases ?_ (fun j hu ↦ ?_) i
    · intro hu; dsimp [gluedRealAux]; split_ifs with hle
      · obtain rfl : u = t (Fin.last (m + 1)).castSucc := le_antisymm hle hu.1
        rw [sub_self, zero_div, Path.extend_zero]
        exact gluedRealAux_apply_last m (t ∘ Fin.castSucc) (ht.comp Fin.strictMono_castSucc)
          (x ∘ Fin.castSucc) (fun k ↦ seg k.castSucc)
      · rfl
    · dsimp [gluedRealAux]
      have hcond : u ≤ t (Fin.last (m + 1)).castSucc := hu.2.trans <| by
        rw [Fin.succ_castSucc]
        exact ht.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j.succ))
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      exact gluedRealAux_apply_mem_Icc m (t ∘ Fin.castSucc) (ht.comp Fin.strictMono_castSucc)
        (x ∘ Fin.castSucc) (fun k ↦ seg k.castSucc) j hu
private lemma continuous_gluedRealAux :
    ∀ (m : ℕ) (t : Fin (m + 2) → ℝ), StrictMono t → ∀ (x : Fin (m + 2) → X)
      (seg : ∀ i : Fin (m + 1), Path (x i.castSucc) (x i.succ)),
      Continuous (gluedRealAux m t x seg)
  | 0, _, _, _, _ => by dsimp [gluedRealAux]; fun_prop
  | m + 1, t, ht, x, seg => by
    dsimp [gluedRealAux]
    refine Continuous.if_le
      (continuous_gluedRealAux m (t ∘ Fin.castSucc) (ht.comp Fin.strictMono_castSucc)
        (x ∘ Fin.castSucc) (fun k ↦ seg k.castSucc))
      (by fun_prop) continuous_id continuous_const fun u hu ↦ ?_
    subst hu; rw [sub_self, zero_div, Path.extend_zero]
    exact gluedRealAux_apply_last m (t ∘ Fin.castSucc) (ht.comp Fin.strictMono_castSucc)
      (x ∘ Fin.castSucc) (fun k ↦ seg k.castSucc)
/-- Glue `n` paths with matching endpoints linearly along the segments of a `StrictPartition n`. -/
def gluedPathOnPartition {n : ℕ} (part : StrictPartition n) (x : Fin (n + 1) → X)
    (seg : ∀ i : Fin n, Path (x i.castSucc) (x i.succ)) : Path (x 0) (x (Fin.last n)) := by
  cases n with
  | zero => exact isEmptyElim part
  | succ m =>
    have ht : StrictMono (fun j : Fin (m + 2) ↦ (part.t j : ℝ)) := fun _ _ h ↦ part.strict_mono h
    exact { toFun := fun u : I ↦ gluedRealAux m (fun j ↦ (part.t j : ℝ)) x seg u
            continuous_toFun := (continuous_gluedRealAux m _ ht x seg).comp continuous_subtype_val
            source' := by
              have h0 := gluedRealAux_apply_mem_Icc m _ ht x seg 0
                ⟨le_rfl, ht.monotone (Fin.zero_le _)⟩
              rw [sub_self, zero_div, Path.extend_zero] at h0; simpa [part.t_zero] using h0
            target' := by simpa [part.t_last] using gluedRealAux_apply_last m _ ht x seg }
theorem gluedPathOnPartition_apply_mem_Icc {n : ℕ} (part : StrictPartition n)
    (x : Fin (n + 1) → X) (seg : ∀ i : Fin n, Path (x i.castSucc) (x i.succ))
    (i : Fin n) {u : I} (hu : u ∈ Icc (part.t i.castSucc) (part.t i.succ)) :
    gluedPathOnPartition part x seg u =
      (seg i).extend (((u : ℝ) - part.t i.castSucc) / ((part.t i.succ : ℝ) - part.t i.castSucc)) :=
  match n, part with
  | 0, part => isEmptyElim part
  | _ + 1, part => gluedRealAux_apply_mem_Icc _ _ (fun _ _ h ↦ part.strict_mono h) x seg i hu
@[simp] theorem gluedPathOnPartition_apply_vertex {n : ℕ} (part : StrictPartition n)
    (x : Fin (n + 1) → X) (seg : ∀ i : Fin n, Path (x i.castSucc) (x i.succ)) (j : Fin (n + 1)) :
    gluedPathOnPartition part x seg (part.t j) = x j := by
  cases n with
  | zero => exact isEmptyElim part
  | succ m =>
    refine Fin.cases (by rw [part.t_zero]; exact (gluedPathOnPartition part x seg).source)
      (fun i ↦ ?_) j
    rw [gluedPathOnPartition_apply_mem_Icc part x seg i ⟨part.t_castSucc_le_succ i, le_rfl⟩,
      div_self (sub_ne_zero.mpr (Subtype.coe_lt_coe.mpr (part.t_castSucc_lt_succ i)).ne'),
      Path.extend_one]
theorem mapsTo_gluedPathOnPartition {n : ℕ} (part : StrictPartition n) (x : Fin (n + 1) → X)
    (seg : ∀ i : Fin n, Path (x i.castSucc) (x i.succ)) {i : Fin n} {U : Set X}
    (hU : range (seg i) ⊆ U) :
    MapsTo (gluedPathOnPartition part x seg) (Icc (part.t i.castSucc) (part.t i.succ)) U := by
  intro u hu; rw [gluedPathOnPartition_apply_mem_Icc part x seg i hu]
  have hlt : (part.t i.castSucc : ℝ) < (part.t i.succ : ℝ) := part.t_castSucc_lt_succ i
  rw [Path.extend_apply _
    ⟨div_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hu.1)) (sub_nonneg.mpr hlt.le),
      (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right (Subtype.coe_le_coe.mpr hu.2) _)⟩]
  exact hU (mem_range_self _)
theorem subpath_gluedPathOnPartition {n : ℕ} (part : StrictPartition n) (x : Fin (n + 1) → X)
    (seg : ∀ i : Fin n, Path (x i.castSucc) (x i.succ)) (i : Fin n) :
    (gluedPathOnPartition part x seg).subpath (part.t i.castSucc) (part.t i.succ) =
      (seg i).cast (gluedPathOnPartition_apply_vertex part x seg i.castSucc)
        (gluedPathOnPartition_apply_vertex part x seg i.succ) := by
  ext s; simp only [Path.coe_subpath, Function.comp_apply, Path.cast_coe]
  rw [gluedPathOnPartition_apply_mem_Icc part x seg i
    ⟨Icc.le_convexComb (part.t_castSucc_le_succ i) s,
      Icc.convexComb_le (part.t_castSucc_le_succ i) s⟩]
  have hpos : (part.t i.succ : ℝ) - (part.t i.castSucc : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (Subtype.coe_lt_coe.mpr (part.t_castSucc_lt_succ i)).ne'
  have hcalc : ((Icc.convexComb (part.t i.castSucc) (part.t i.succ) s : ℝ) - part.t i.castSucc) /
      ((part.t i.succ : ℝ) - part.t i.castSucc) = (s : ℝ) := by
    rw [Icc.coe_convexComb]
    have : (1 - (s : ℝ)) * part.t i.castSucc + (s : ℝ) * part.t i.succ - part.t i.castSucc =
        (s : ℝ) * ((part.t i.succ : ℝ) - part.t i.castSucc) := by ring
    rw [this, mul_div_cancel_right₀ _ hpos]
  rw [hcalc, Path.extend_apply _ s.2]
private lemma concat_cast_vertices {n : ℕ} {p q : Fin (n + 1) → X} (hp : p = q)
    (F : ∀ k : Fin n, Path (p k.castSucc) (p k.succ))
    (G : ∀ k : Fin n, Path (q k.castSucc) (q k.succ)) (hFG : ∀ k s, F k s = G k s) :
    (Path.concat p F).cast (congrFun hp 0).symm (congrFun hp (Fin.last n)).symm =
      Path.concat q G := by
  subst hp; have h : F = G := funext fun k ↦ Path.ext (funext (hFG k)); subst h; rfl
theorem homotopic_gluedPathOnPartition_concat {n : ℕ} (part : StrictPartition n)
    (x : Fin (n + 1) → X) (seg : ∀ i : Fin n, Path (x i.castSucc) (x i.succ)) :
    (gluedPathOnPartition part x seg).Homotopic (Path.concat x seg) := by
  let γ := gluedPathOnPartition part x seg
  have hp : γ ∘ part.t = x := funext (gluedPathOnPartition_apply_vertex part x seg)
  have h1 := (Path.Homotopic.concat_subpath γ part.t).pathCast
    (congrFun hp 0).symm (congrFun hp (Fin.last n)).symm
  rw [concat_cast_vertices hp _ seg (fun k s ↦ by
    simpa using congrArg (fun p ↦ p s) (subpath_gluedPathOnPartition part x seg k))] at h1
  have hrhs : (γ.subpath (part.t 0) (part.t (Fin.last n))).cast
      (congrFun hp 0).symm (congrFun hp (Fin.last n)).symm = γ := by ext s; simp
  rw [hrhs] at h1; exact h1.symm
end GluedPath

/-! ### Loop classes and right cosets in path-concatenation order -/

section LoopAndCoset
variable {X : Type*} [TopologicalSpace X] {x₀ : X}
/-- The compact-open loop space based at `x₀`. -/
abbrev LoopSpace (x₀ : X) : Type _ := Path x₀ x₀
/-- Map a loop at `x₀` to its homotopy class in `FundamentalGroup X x₀`. -/
def loopToFundamentalGroup (γ : Path x₀ x₀) : FundamentalGroup X x₀ :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
theorem loopToFundamentalGroup_def (γ : Path x₀ x₀) :
    loopToFundamentalGroup γ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by rfl
@[simp] theorem loopToFundamentalGroup_refl (x₀ : X) :
    loopToFundamentalGroup (Path.refl x₀) = 1 := by rfl
@[simp] theorem loopToFundamentalGroup_symm (γ : Path x₀ x₀) :
    loopToFundamentalGroup γ.symm = (loopToFundamentalGroup γ)⁻¹ := by rfl
@[simp] theorem loopToFundamentalGroup_trans (γ δ : Path x₀ x₀) :
    loopToFundamentalGroup (γ.trans δ) = loopToFundamentalGroup δ * loopToFundamentalGroup γ := by
  rfl
theorem loopToFundamentalGroup_eq_of_homotopic {γ δ : Path x₀ x₀} (h : γ.Homotopic δ) :
    loopToFundamentalGroup γ = loopToFundamentalGroup δ :=
  congrArg FundamentalGroup.fromPath (Quotient.sound h)
theorem loopToFundamentalGroup_eq_iff {γ δ : Path x₀ x₀} :
    loopToFundamentalGroup γ = loopToFundamentalGroup δ ↔ γ.Homotopic δ :=
  ⟨fun h ↦ Path.Homotopic.Quotient.exact (congrArg FundamentalGroup.toPath h),
    loopToFundamentalGroup_eq_of_homotopic⟩
theorem surjective_loopToFundamentalGroup (x₀ : X) :
    Function.Surjective (loopToFundamentalGroup (x₀ := x₀)) := fun g ↦
  let ⟨γ, hγ⟩ : ∃ γ : Path x₀ x₀, Path.Homotopic.Quotient.mk γ = g.toPath :=
    Quotient.inductionOn g.toPath fun γ ↦ ⟨γ, rfl⟩
  ⟨γ, by rw [loopToFundamentalGroup_def, hγ]⟩
/-- Fundamental-group loop class represented by `α.trans β.symm` for paths `α, β : Path x₀ y`. -/
def loopOfPair {y : X} (α β : Path x₀ y) : FundamentalGroup X x₀ :=
  loopToFundamentalGroup (α.trans β.symm)
theorem loopOfPair_def {y : X} (α β : Path x₀ y) :
    loopOfPair α β = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (α.trans β.symm)) := by
  rfl
@[simp] theorem loopOfPair_self {y : X} (α : Path x₀ y) : loopOfPair α α = 1 :=
  loopToFundamentalGroup_eq_of_homotopic (Path.Homotopic.trans_symm α)
theorem loopOfPair_symm {y : X} (α β : Path x₀ y) : loopOfPair β α = (loopOfPair α β)⁻¹ := by
  rw [loopOfPair, loopOfPair, ← loopToFundamentalGroup_symm, Path.trans_symm, Path.symm_symm]
theorem loopOfPair_trans {y : X} (α β γ : Path x₀ y) :
    loopOfPair α γ = loopOfPair β γ * loopOfPair α β := by
  rw [loopOfPair, loopOfPair, loopOfPair, ← loopToFundamentalGroup_trans]
  exact loopToFundamentalGroup_eq_of_homotopic
    (((Path.Homotopic.trans_assoc α β.symm (β.trans γ.symm)).trans
      ((Path.Homotopic.refl α).hcomp (Path.Homotopic.trans_assoc β.symm β γ.symm).symm)).trans
      ((Path.Homotopic.refl α).hcomp
        (Path.Homotopic.trans_left_of_nullhomotopic (Path.Homotopic.symm_trans β)))).symm
theorem loopOfPair_eq_of_homotopic {y : X} {α α' β β' : Path x₀ y}
    (hα : α.Homotopic α') (hβ : β.Homotopic β') : loopOfPair α β = loopOfPair α' β' :=
  loopToFundamentalGroup_eq_of_homotopic (hα.hcomp hβ.symm₂)
@[simp] theorem loopOfPair_append_right {y z : X} (α β : Path x₀ y) (δ : Path y z) :
    loopOfPair (α.trans δ) (β.trans δ) = loopOfPair α β := by
  rw [loopOfPair, loopOfPair, Path.trans_symm]
  exact loopToFundamentalGroup_eq_of_homotopic (((Path.Homotopic.trans_assoc α δ _).trans
    ((Path.Homotopic.refl α).hcomp (Path.Homotopic.trans_assoc δ δ.symm β.symm).symm)).trans
    ((Path.Homotopic.refl α).hcomp
      (Path.Homotopic.trans_left_of_nullhomotopic (Path.Homotopic.trans_symm δ))))
@[simp] theorem loopOfPair_cast {y y' : X} (α β : Path x₀ y) (hy : y' = y) :
    loopOfPair (α.cast rfl hy) (β.cast rfl hy) = loopOfPair α β := by subst hy; rfl
theorem loopOfPair_loops (α β : Path x₀ x₀) :
    loopOfPair α β = (loopToFundamentalGroup β)⁻¹ * loopToFundamentalGroup α := by
  rw [loopOfPair, loopToFundamentalGroup_trans, loopToFundamentalGroup_symm]
theorem loopOfPair_eq_one_iff {y : X} {α β : Path x₀ y} : loopOfPair α β = 1 ↔ α.Homotopic β := by
  rw [loopOfPair, ← loopToFundamentalGroup_refl x₀, loopToFundamentalGroup_eq_iff]
  exact ⟨Path.Homotopic.of_trans_symm,
    fun h ↦ (h.hcomp (.refl β.symm)).trans (Path.Homotopic.trans_symm β)⟩
/-- Membership `g ∈ H k` in the right coset of `H` in path-concatenation order (`k⁻¹ * g ∈ H`). -/
def inRightCoset (H : Subgroup (FundamentalGroup X x₀))
    (g k : FundamentalGroup X x₀) : Prop := k⁻¹ * g ∈ H
theorem inRightCoset_def (H : Subgroup (FundamentalGroup X x₀))
    (g k : FundamentalGroup X x₀) : inRightCoset H g k ↔ k⁻¹ * g ∈ H := by rfl
@[simp, grind =] theorem inRightCoset_iff (H : Subgroup (FundamentalGroup X x₀))
    (g k : FundamentalGroup X x₀) : inRightCoset H g k ↔ k⁻¹ * g ∈ H := by rfl
theorem inRightCoset_loopToFundamentalGroup_iff
    (H : Subgroup (FundamentalGroup X x₀)) (γ δ : Path x₀ x₀) :
    inRightCoset H (loopToFundamentalGroup γ) (loopToFundamentalGroup δ) ↔
      loopOfPair γ δ ∈ H := by rw [inRightCoset_iff, loopOfPair_loops]
theorem inRightCoset_iff_quotientGroup_eq (H : Subgroup (FundamentalGroup X x₀))
    (g k : FundamentalGroup X x₀) :
    inRightCoset H g k ↔ (g : FundamentalGroup X x₀ ⧸ H) = (k : FundamentalGroup X x₀ ⧸ H) := by
  rw [QuotientGroup.eq]; exact ⟨fun h ↦ by simpa using H.inv_mem h,
    fun h ↦ by simpa using H.inv_mem h⟩
end LoopAndCoset

/-! ### `H`-equivalence on based paths and the underlying endpoint quotient -/

section EndpointQuotient
variable {X : Type*} [TopologicalSpace X] {x₀ : X}
/-- Two based paths `α, β` starting at `x₀` are `H`-equivalent (`α ∼_H β`) if they share the same
endpoint and `α * β⁻¹` represents an element of `H`. -/
def simH (H : Subgroup (FundamentalGroup X x₀)) (α β : BasedPath x₀) : Prop :=
  ∃ h : BasedPath.endpoint α = BasedPath.endpoint β,
    loopOfPair (α.toPath.cast rfl h.symm) β.toPath ∈ H
theorem simH_def (H : Subgroup (FundamentalGroup X x₀)) (α β : BasedPath x₀) :
    simH H α β ↔ ∃ h : BasedPath.endpoint α = BasedPath.endpoint β,
      loopOfPair (α.toPath.cast rfl h.symm) β.toPath ∈ H := by rfl
@[simp] theorem simH_refl (H : Subgroup (FundamentalGroup X x₀)) (α : BasedPath x₀) :
    simH H α α := ⟨rfl, by simp⟩
private lemma loopOfPair_cast_symm {u v : X} (p : Path x₀ u) (q : Path x₀ v) (h : u = v) :
    loopOfPair (q.cast rfl h) p = (loopOfPair (p.cast rfl h.symm) q)⁻¹ := by
  subst h; exact loopOfPair_symm _ _
private lemma loopOfPair_cast_trans {u v w : X} (p : Path x₀ u) (q : Path x₀ v)
    (r : Path x₀ w) (h₁ : u = v) (h₂ : v = w) :
    loopOfPair (p.cast rfl (h₁.trans h₂).symm) r =
      loopOfPair (q.cast rfl h₂.symm) r * loopOfPair (p.cast rfl h₁.symm) q := by
  subst h₁ h₂; exact loopOfPair_trans p q r
theorem simH.symm {H : Subgroup (FundamentalGroup X x₀)} {α β : BasedPath x₀}
    (h : simH H α β) : simH H β α := by
  obtain ⟨hend, hmem⟩ := h; refine ⟨hend.symm, ?_⟩
  convert H.inv_mem hmem using 1; exact loopOfPair_cast_symm α.toPath β.toPath hend
theorem simH.trans {H : Subgroup (FundamentalGroup X x₀)} {α β γ : BasedPath x₀}
    (h₁ : simH H α β) (h₂ : simH H β γ) : simH H α γ :=
  let ⟨hαβ, hm₁⟩ := h₁; let ⟨hβγ, hm₂⟩ := h₂
  ⟨hαβ.trans hβγ,
    (loopOfPair_cast_trans α.toPath β.toPath γ.toPath hαβ hβγ).symm ▸ H.mul_mem hm₂ hm₁⟩
theorem equivalence_simH (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) :
    Equivalence (simH H) := ⟨simH_refl H, simH.symm, simH.trans⟩
/-- The setoid of `H`-equivalence on `BasedPath x₀`. -/
def simHSetoid (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) : Setoid (BasedPath x₀) :=
  ⟨simH H, equivalence_simH x₀ H⟩
private lemma loopOfPair_ofPath {y : X} (α β : Path x₀ y)
    (h : BasedPath.endpoint (BasedPath.ofPath α) = BasedPath.endpoint (BasedPath.ofPath β)) :
    loopOfPair ((BasedPath.ofPath α).toPath.cast rfl h.symm) (BasedPath.ofPath β).toPath =
      loopOfPair α β := by
  have hα : (BasedPath.ofPath α).toPath.cast rfl h.symm =
      α.cast rfl (BasedPath.endpoint_ofPath β) := by ext t; rfl
  have hβ : (BasedPath.ofPath β).toPath = β.cast rfl (BasedPath.endpoint_ofPath β) := by ext t; rfl
  rw [hα, hβ, loopOfPair_cast]
@[simp] theorem simH_ofPath_iff {y : X} (H : Subgroup (FundamentalGroup X x₀)) (α β : Path x₀ y) :
    simH H (BasedPath.ofPath α) (BasedPath.ofPath β) ↔ loopOfPair α β ∈ H :=
  ⟨fun ⟨hend, hmem⟩ ↦ by rwa [loopOfPair_ofPath α β hend] at hmem,
    fun h ↦ ⟨by simp, by rwa [loopOfPair_ofPath α β (by simp)]⟩⟩
/-- The underlying set of `H`-equivalence classes of based paths starting at `x₀`. -/
def EndpointQuotient (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) : Type _ :=
  Quotient (simHSetoid x₀ H)
/-- Quotient map sending a based path `α` to `[α]_H`. -/
def mkH (H : Subgroup (FundamentalGroup X x₀)) (α : BasedPath x₀) : EndpointQuotient x₀ H :=
  Quotient.mk (simHSetoid x₀ H) α
/-- Quotient map sending an ordinary path `α : Path x₀ x` to `[α]_H`. -/
def mkHPath {x : X} (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) :
    EndpointQuotient x₀ H := mkH H (BasedPath.ofPath α)
@[simp] theorem mkH_ofPath {x : X} (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) :
    mkH H (BasedPath.ofPath α) = mkHPath H α := by rfl
theorem mkH_eq_iff {H : Subgroup (FundamentalGroup X x₀)} {α β : BasedPath x₀} :
    mkH H α = mkH H β ↔ simH H α β := Quotient.eq
@[simp] theorem mkHPath_eq_iff {x : X} {H : Subgroup (FundamentalGroup X x₀)} {α β : Path x₀ x} :
    mkHPath H α = mkHPath H β ↔ loopOfPair α β ∈ H := by
  rw [mkHPath, mkHPath, mkH_eq_iff, simH_ofPath_iff]
theorem mkHPath_eq_of_homotopic {x : X} (H : Subgroup (FundamentalGroup X x₀))
    {α β : Path x₀ x} (h : α.Homotopic β) : mkHPath H α = mkHPath H β := by
  rw [mkHPath_eq_iff, loopOfPair_eq_one_iff.mpr h]; exact H.one_mem
@[simp] theorem mkHPath_cast {x y : X} (H : Subgroup (FundamentalGroup X x₀))
    (α : Path x₀ x) (h : y = x) : mkHPath H (α.cast rfl h) = mkHPath H α := by
  rw [mkHPath, BasedPath.ofPath_cast, mkH_ofPath]
theorem mkHPath_trans_congr {x y : X} {H : Subgroup (FundamentalGroup X x₀)}
    {α α' : Path x₀ x} (h : mkHPath H α = mkHPath H α') (β : Path x y) :
    mkHPath H (α.trans β) = mkHPath H (α'.trans β) := by
  rw [mkHPath_eq_iff] at h ⊢; rwa [loopOfPair_append_right]
theorem surjective_mkH (H : Subgroup (FundamentalGroup X x₀)) :
    Function.Surjective (mkH H) := Quotient.mk_surjective
theorem exists_mkHPath_eq (H : Subgroup (FundamentalGroup X x₀)) (p : EndpointQuotient x₀ H) :
    ∃ (x : X) (α : Path x₀ x), p = mkHPath H α := by
  obtain ⟨γ, rfl⟩ := surjective_mkH H p; exact ⟨BasedPath.endpoint γ, γ.toPath, rfl⟩
/-- The endpoint projection `EndpointQuotient x₀ H → X` sending `[α]_H` to `α(1)`. -/
def endpointProj {H : Subgroup (FundamentalGroup X x₀)} : EndpointQuotient x₀ H → X :=
  Quotient.lift BasedPath.endpoint fun _ _ ⟨h, _⟩ ↦ h
@[simp] theorem endpointProj_mkH (H : Subgroup (FundamentalGroup X x₀)) (α : BasedPath x₀) :
    endpointProj (mkH H α) = BasedPath.endpoint α := by rfl
@[simp] theorem endpointProj_mkHPath {x : X} (H : Subgroup (FundamentalGroup X x₀))
    (α : Path x₀ x) : endpointProj (mkHPath H α) = x := BasedPath.endpoint_ofPath α
@[simp] theorem range_endpointProj (H : Subgroup (FundamentalGroup X x₀)) :
    range (endpointProj (x₀ := x₀) (H := H)) = pathComponent x₀ := by
  ext x; refine ⟨?_, fun h ↦ ⟨mkHPath H h.somePath, endpointProj_mkHPath H _⟩⟩
  rintro ⟨p, rfl⟩; obtain ⟨y, α, rfl⟩ := exists_mkHPath_eq H p; rw [endpointProj_mkHPath]; exact ⟨α⟩
/-- Dependent eliminator for `EndpointQuotient x₀ H`. -/
def endpointQuotientRec {H : Subgroup (FundamentalGroup X x₀)}
    {motive : EndpointQuotient x₀ H → Sort*} (f : ∀ α : BasedPath x₀, motive (mkH H α))
    (hf : ∀ α β : BasedPath x₀, simH H α β → HEq (f α) (f β)) (p : EndpointQuotient x₀ H) :
    motive p := Quotient.hrecOn p f hf
@[simp] theorem endpointQuotientRec_mkH {H : Subgroup (FundamentalGroup X x₀)}
    {motive : EndpointQuotient x₀ H → Sort*} (f : ∀ α : BasedPath x₀, motive (mkH H α))
    (hf : ∀ α β : BasedPath x₀, simH H α β → HEq (f α) (f β)) (α : BasedPath x₀) :
    endpointQuotientRec f hf (mkH H α) = f α := by rfl
end EndpointQuotient

/-! ### Compact-open quotient topology (`topTopology` and `TopEndpointSpace`) -/

section TopEndpointSpace
variable {X : Type*} [TopologicalSpace X] {x₀ : X}
/-- The quotient topology on `EndpointQuotient x₀ H` coinduced from `BasedPath x₀`. -/
@[expose, instance_reducible]
def topTopology (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) :
    TopologicalSpace (EndpointQuotient x₀ H) := TopologicalSpace.coinduced (mkH H) inferInstance
theorem isOpen_topTopology_iff {H : Subgroup (FundamentalGroup X x₀)}
    {S : Set (EndpointQuotient x₀ H)} :
    IsOpen[topTopology x₀ H] S ↔ IsOpen (mkH H ⁻¹' S) := isOpen_coinduced
theorem isClosed_topTopology_iff {H : Subgroup (FundamentalGroup X x₀)}
    {S : Set (EndpointQuotient x₀ H)} :
    IsClosed[topTopology x₀ H] S ↔ IsClosed (mkH H ⁻¹' S) := isClosed_coinduced
/-- Endpoint space equipped with the compact-open quotient topology (`X̃_H^top`). -/
@[ext]
structure TopEndpointSpace (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) where
  /-- Wrap an `H`-equivalence class in `TopEndpointSpace x₀ H`. -/
  mk ::
  /-- Underlying `H`-equivalence class of based paths. -/
  val : EndpointQuotient x₀ H
/-- Canonical equivalence `EndpointQuotient x₀ H ≃ TopEndpointSpace x₀ H`. -/
@[expose] def toTop {H : Subgroup (FundamentalGroup X x₀)} :
    EndpointQuotient x₀ H ≃ TopEndpointSpace x₀ H :=
  ⟨TopEndpointSpace.mk, TopEndpointSpace.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Canonical equivalence `TopEndpointSpace x₀ H ≃ EndpointQuotient x₀ H`. -/
@[expose] def ofTop {H : Subgroup (FundamentalGroup X x₀)} :
    TopEndpointSpace x₀ H ≃ EndpointQuotient x₀ H := toTop.symm
@[simp] theorem ofTop_toTop {H : Subgroup (FundamentalGroup X x₀)} (p : EndpointQuotient x₀ H) :
    ofTop (toTop p) = p := by rfl
@[simp] theorem toTop_ofTop {H : Subgroup (FundamentalGroup X x₀)} (p : TopEndpointSpace x₀ H) :
    toTop (ofTop p) = p := by rfl
instance instTopologicalSpaceTopEndpointSpace (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) :
    TopologicalSpace (TopEndpointSpace x₀ H) := TopologicalSpace.induced ofTop (topTopology x₀ H)
/-- Quotient projection `BasedPath x₀ → TopEndpointSpace x₀ H`. -/
@[expose] def mkTop (H : Subgroup (FundamentalGroup X x₀)) (α : BasedPath x₀) :
    TopEndpointSpace x₀ H :=
  toTop (mkH H α)
/-- Path constructor for `TopEndpointSpace x₀ H`. -/
@[expose] def mkTopPath {x : X} (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) :
    TopEndpointSpace x₀ H := toTop (mkHPath H α)
@[simp] theorem ofTop_mkTop (H : Subgroup (FundamentalGroup X x₀)) (α : BasedPath x₀) :
    ofTop (mkTop H α) = mkH H α := by rfl
@[simp] theorem ofTop_mkTopPath {x : X} (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) :
    ofTop (mkTopPath H α) = mkHPath H α := by rfl
theorem mkTop_eq_iff {H : Subgroup (FundamentalGroup X x₀)} {α β : BasedPath x₀} :
    mkTop H α = mkTop H β ↔ simH H α β := by
  rw [← ofTop.apply_eq_iff_eq, ofTop_mkTop, ofTop_mkTop, mkH_eq_iff]
@[simp] theorem mkTopPath_eq_iff {x : X} {H : Subgroup (FundamentalGroup X x₀)}
    {α β : Path x₀ x} : mkTopPath H α = mkTopPath H β ↔ loopOfPair α β ∈ H := by
  rw [← ofTop.apply_eq_iff_eq, ofTop_mkTopPath, ofTop_mkTopPath, mkHPath_eq_iff]
theorem isQuotientMap_mkTop (H : Subgroup (FundamentalGroup X x₀)) :
    IsQuotientMap (mkTop (x₀ := x₀) H) := by
  refine ⟨⟨?_⟩, toTop.surjective.comp (surjective_mkH H)⟩
  ext s; let _ := topTopology x₀ H; rw [isOpen_induced_iff, isOpen_coinduced]
  refine ⟨fun ⟨_, ht, hts⟩ ↦ hts ▸ ht, fun hs ↦ ⟨ofTop '' s, ?_, ofTop.injective.preimage_image s⟩⟩
  rw [isOpen_coinduced]; convert hs using 1; ext α
  exact ⟨fun ⟨x, hx, h⟩ ↦ by cases x; cases h; exact hx, fun h ↦ ⟨_, h, rfl⟩⟩
@[fun_prop] theorem continuous_mkTop (H : Subgroup (FundamentalGroup X x₀)) :
    Continuous (mkTop (x₀ := x₀) H) := (isQuotientMap_mkTop H).continuous
/-- The endpoint projection `TopEndpointSpace x₀ H → X`. -/
@[expose] def endpointProjTop {H : Subgroup (FundamentalGroup X x₀)} (p : TopEndpointSpace x₀ H) :
    X :=
  endpointProj (ofTop p)
@[simp] theorem endpointProjTop_mkTop (H : Subgroup (FundamentalGroup X x₀)) (α : BasedPath x₀) :
    endpointProjTop (mkTop H α) = BasedPath.endpoint α := by rfl
@[simp] theorem endpointProjTop_mkTopPath {x : X} (H : Subgroup (FundamentalGroup X x₀))
    (α : Path x₀ x) : endpointProjTop (mkTopPath H α) = x := BasedPath.endpoint_ofPath α
@[fun_prop] theorem continuous_endpointProjTop (H : Subgroup (FundamentalGroup X x₀)) :
    Continuous (endpointProjTop (x₀ := x₀) (H := H)) :=
  (isQuotientMap_mkTop H).continuous_iff.mpr BasedPath.continuous_endpoint
theorem isOpenMap_endpointProjTop [LocallyPathConnectedSpace X]
    (H : Subgroup (FundamentalGroup X x₀)) : IsOpenMap (endpointProjTop (x₀ := x₀) (H := H)) :=
  IsOpenMap.of_comp (continuous_mkTop H) (isQuotientMap_mkTop H).surjective
    (BasedPath.isOpenMap_endpoint x₀)
instance instNonemptyTopEndpointSpace (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) :
    Nonempty (TopEndpointSpace x₀ H) := ⟨mkTopPath H (Path.refl x₀)⟩
private lemma subgroupQuotientMap_ofBasedPath_eq_iff
    (H : Subgroup (FundamentalGroup X x₀)) {α β : BasedPath x₀} :
    TauCeti.UniversalCover.subgroupQuotientMap x₀ H (TauCeti.UniversalCover.ofBasedPath x₀ α) =
      TauCeti.UniversalCover.subgroupQuotientMap x₀ H (TauCeti.UniversalCover.ofBasedPath x₀ β) ↔
      simH H α β := by
  rw [TauCeti.UniversalCover.subgroupQuotientMap_eq_iff]; constructor
  · rintro ⟨⟨g, hg⟩, hsmul⟩
    change g • TauCeti.UniversalCover.ofBasedPath x₀ β =
      TauCeti.UniversalCover.ofBasedPath x₀ α at hsmul
    have hend : BasedPath.endpoint α = BasedPath.endpoint β := by
      simpa using (congrArg TauCeti.UniversalCover.proj hsmul).symm
    refine ⟨hend, ?_⟩
    rw [TauCeti.UniversalCover.ofBasedPath_def, TauCeti.UniversalCover.ofBasedPath_def,
      TauCeti.UniversalCover.smul_mk] at hsmul
    obtain ⟨_, hq⟩ := TauCeti.UniversalCover.mk.injEq _ _ _ _ |>.mp hsmul
    have hcast : HEq (Path.Homotopic.Quotient.mk α.toPath)
        (Path.Homotopic.Quotient.mk (α.toPath.cast rfl hend.symm)) :=
      Path.Homotopic.hpath_hext fun _ ↦ rfl
    have htrans := congrArg (fun r ↦ r.trans (Path.Homotopic.Quotient.mk β.toPath).symm)
      (eq_of_heq (hq.trans hcast))
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans] at htrans
    have hginv : g⁻¹ = loopOfPair (α.toPath.cast rfl hend.symm) β.toPath := by
      rw [loopOfPair_def, ← htrans]
    rw [← hginv]; exact H.inv_mem hg
  · rintro ⟨hend, hmem⟩
    let g : FundamentalGroup X x₀ := (loopOfPair (α.toPath.cast rfl hend.symm) β.toPath)⁻¹
    refine ⟨⟨g, H.inv_mem hmem⟩, ?_⟩
    change g • TauCeti.UniversalCover.ofBasedPath x₀ β = TauCeti.UniversalCover.ofBasedPath x₀ α
    rw [TauCeti.UniversalCover.ofBasedPath_def, TauCeti.UniversalCover.ofBasedPath_def,
      TauCeti.UniversalCover.smul_mk]
    have hcast : HEq (Path.Homotopic.Quotient.mk (α.toPath.cast rfl hend.symm))
        (Path.Homotopic.Quotient.mk α.toPath) := Path.Homotopic.hpath_hext fun _ ↦ rfl
    refine TauCeti.UniversalCover.ext hend.symm ((heq_of_eq ?_).trans hcast)
    simp only [g, inv_inv, loopOfPair_def, FundamentalGroup.toPath, FundamentalGroup.toArrow,
      FundamentalGroup.fromPath, FundamentalGroup.fromArrow, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
/-- Canonical homeomorphism `TopEndpointSpace x₀ H ≃ₜ TauCeti.UniversalCover.SubgroupQuotient x₀ H`
over `X`. -/
def topEndpointSpaceHomeomorphSubgroupQuotient (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) :
    TopEndpointSpace x₀ H ≃ₜ TauCeti.UniversalCover.SubgroupQuotient x₀ H := by
  let q₂ : BasedPath x₀ → TauCeti.UniversalCover.SubgroupQuotient x₀ H :=
    TauCeti.UniversalCover.subgroupQuotientMap x₀ H ∘ TauCeti.UniversalCover.ofBasedPath x₀
  have hq_sub : IsQuotientMap (TauCeti.UniversalCover.subgroupQuotientMap x₀ H) := by
    have heq : TauCeti.UniversalCover.subgroupQuotientMap x₀ H =
        @Quotient.mk' _ (MulAction.orbitRel H (TauCeti.UniversalCover x₀)) :=
      funext fun e ↦ TauCeti.UniversalCover.subgroupQuotientMap_apply x₀ H e
    rw [heq]; exact isQuotientMap_quotient_mk'
  have hq₂ : IsQuotientMap q₂ := hq_sub.comp (TauCeti.UniversalCover.isQuotientMap_ofBasedPath x₀)
  let toFunQuot : EndpointQuotient x₀ H → TauCeti.UniversalCover.SubgroupQuotient x₀ H :=
    Quotient.lift q₂ fun _ _ h ↦ (subgroupQuotientMap_ofBasedPath_eq_iff H).mpr h
  let e := Equiv.ofBijective (toFunQuot ∘ ofTop) ⟨fun p₁ p₂ h ↦ by
      obtain ⟨α, rfl⟩ := (isQuotientMap_mkTop H).surjective p₁
      obtain ⟨β, rfl⟩ := (isQuotientMap_mkTop H).surjective p₂
      exact mkTop_eq_iff.mpr ((subgroupQuotientMap_ofBasedPath_eq_iff H).mp h),
     fun z ↦ let ⟨α, hα⟩ := hq₂.surjective z; ⟨mkTop H α, hα⟩⟩
  have hcont : Continuous e := (isQuotientMap_mkTop H).continuous_iff.mpr hq₂.continuous
  have hcont_symm : Continuous e.symm := hq₂.continuous_iff.mpr (by
    have hcomp' : e.symm ∘ q₂ = mkTop H := funext fun α ↦ e.injective <| by
      change e (e.symm (q₂ α)) = e (mkTop H α); rw [e.apply_symm_apply]; rfl
    rw [hcomp']; exact (isQuotientMap_mkTop H).continuous)
  exact ⟨e, hcont, hcont_symm⟩
@[simp] theorem topEndpointSpaceHomeomorphSubgroupQuotient_mkTop
    (H : Subgroup (FundamentalGroup X x₀)) (α : BasedPath x₀) :
    topEndpointSpaceHomeomorphSubgroupQuotient x₀ H (mkTop H α) =
      TauCeti.UniversalCover.subgroupQuotientMap x₀ H (TauCeti.UniversalCover.ofBasedPath x₀ α) :=
  by rfl
@[simp] theorem subgroupQuotientProj_topEndpointSpaceHomeomorphSubgroupQuotient
    (H : Subgroup (FundamentalGroup X x₀)) (p : TopEndpointSpace x₀ H) :
    TauCeti.UniversalCover.subgroupQuotientProj x₀ H
        (topEndpointSpaceHomeomorphSubgroupQuotient x₀ H p) = endpointProjTop p := by
  obtain ⟨α, rfl⟩ := (isQuotientMap_mkTop H).surjective p
  simp [TauCeti.UniversalCover.ofBasedPath_def]
end TopEndpointSpace

/-! ### Whisker topology (`whiskerSet`, `whiskerTopology`, and `WhiskerEndpointSpace`) -/

section WhiskerEndpointSpace
variable {X : Type*} [TopologicalSpace X] {x₀ : X}
/-- Endpoint space equipped with Spanier's whisker topology (`X̃_H^wh`). -/
@[ext]
structure WhiskerEndpointSpace (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) where
  /-- Wrap an `H`-equivalence class in `WhiskerEndpointSpace x₀ H`. -/
  mk ::
  /-- Underlying `H`-equivalence class of based paths. -/
  val : EndpointQuotient x₀ H
/-- Canonical equivalence `EndpointQuotient x₀ H ≃ WhiskerEndpointSpace x₀ H`. -/
@[expose] def toWhisker {H : Subgroup (FundamentalGroup X x₀)} :
    EndpointQuotient x₀ H ≃ WhiskerEndpointSpace x₀ H :=
  ⟨WhiskerEndpointSpace.mk, WhiskerEndpointSpace.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Canonical equivalence `WhiskerEndpointSpace x₀ H ≃ EndpointQuotient x₀ H`. -/
@[expose] def ofWhisker {H : Subgroup (FundamentalGroup X x₀)} :
    WhiskerEndpointSpace x₀ H ≃ EndpointQuotient x₀ H := toWhisker.symm
@[simp] theorem ofWhisker_toWhisker {H : Subgroup (FundamentalGroup X x₀)}
    (p : EndpointQuotient x₀ H) : ofWhisker (toWhisker p) = p := by rfl
@[simp] theorem toWhisker_ofWhisker {H : Subgroup (FundamentalGroup X x₀)}
    (p : WhiskerEndpointSpace x₀ H) : toWhisker (ofWhisker p) = p := by rfl
/-- Projection `BasedPath x₀ → WhiskerEndpointSpace x₀ H`. -/
@[expose] def mkWhisker (H : Subgroup (FundamentalGroup X x₀)) (α : BasedPath x₀) :
    WhiskerEndpointSpace x₀ H := toWhisker (mkH H α)
/-- Path constructor for `WhiskerEndpointSpace x₀ H`. -/
@[expose] def mkWhiskerPath {x : X} (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) :
    WhiskerEndpointSpace x₀ H := toWhisker (mkHPath H α)
@[simp] theorem ofWhisker_mkWhisker (H : Subgroup (FundamentalGroup X x₀)) (α : BasedPath x₀) :
    ofWhisker (mkWhisker H α) = mkH H α := by rfl
@[simp] theorem ofWhisker_mkWhiskerPath {x : X} (H : Subgroup (FundamentalGroup X x₀))
    (α : Path x₀ x) : ofWhisker (mkWhiskerPath H α) = mkHPath H α := by rfl
theorem mkWhisker_eq_iff {H : Subgroup (FundamentalGroup X x₀)} {α β : BasedPath x₀} :
    mkWhisker H α = mkWhisker H β ↔ simH H α β := by
  rw [← ofWhisker.apply_eq_iff_eq, ofWhisker_mkWhisker, ofWhisker_mkWhisker, mkH_eq_iff]
@[simp] theorem mkWhiskerPath_eq_iff {x : X} {H : Subgroup (FundamentalGroup X x₀)}
    {α β : Path x₀ x} : mkWhiskerPath H α = mkWhiskerPath H β ↔ loopOfPair α β ∈ H := by
  rw [← ofWhisker.apply_eq_iff_eq, ofWhisker_mkWhiskerPath, ofWhisker_mkWhiskerPath, mkHPath_eq_iff]
theorem mkWhiskerPath_eq_of_homotopic {x : X} (H : Subgroup (FundamentalGroup X x₀))
    {α β : Path x₀ x} (h : α.Homotopic β) : mkWhiskerPath H α = mkWhiskerPath H β :=
  congrArg toWhisker (mkHPath_eq_of_homotopic H h)
@[simp] theorem mkWhiskerPath_cast {x y : X} (H : Subgroup (FundamentalGroup X x₀))
    (α : Path x₀ x) (h : y = x) : mkWhiskerPath H (α.cast rfl h) = mkWhiskerPath H α :=
  congrArg toWhisker (mkHPath_cast H α h)
theorem mkWhiskerPath_trans_congr {x y : X} {H : Subgroup (FundamentalGroup X x₀)}
    {α α' : Path x₀ x} (h : mkWhiskerPath H α = mkWhiskerPath H α') (β : Path x y) :
    mkWhiskerPath H (α.trans β) = mkWhiskerPath H (α'.trans β) :=
  congrArg toWhisker (mkHPath_trans_congr (toWhisker.injective h) β)
theorem exists_mkWhiskerPath_eq (H : Subgroup (FundamentalGroup X x₀))
    (p : WhiskerEndpointSpace x₀ H) : ∃ (x : X) (α : Path x₀ x), p = mkWhiskerPath H α := by
  obtain ⟨x, α, h⟩ := exists_mkHPath_eq H (ofWhisker p)
  exact ⟨x, α, by rw [← toWhisker_ofWhisker p, h]; rfl⟩
/-- The endpoint projection `p_H : WhiskerEndpointSpace x₀ H → X`. -/
@[expose] def endpointProjWh {H : Subgroup (FundamentalGroup X x₀)}
    (p : WhiskerEndpointSpace x₀ H) : X :=
  endpointProj (ofWhisker p)
@[simp] theorem endpointProjWh_mkWhisker (H : Subgroup (FundamentalGroup X x₀))
    (α : BasedPath x₀) : endpointProjWh (mkWhisker H α) = BasedPath.endpoint α := by rfl
@[simp] theorem endpointProjWh_mkWhiskerPath {x : X} (H : Subgroup (FundamentalGroup X x₀))
    (α : Path x₀ x) : endpointProjWh (mkWhiskerPath H α) = x := BasedPath.endpoint_ofPath α
/-- Basic whisker set `([α]_H, U)` in `WhiskerEndpointSpace x₀ H`. -/
@[expose] def whiskerSetWh (H : Subgroup (FundamentalGroup X x₀)) {x : X} (α : Path x₀ x)
    (U : Set X) : Set (WhiskerEndpointSpace x₀ H) :=
  {q | ∃ (y : X) (β : Path x y), range β ⊆ U ∧ q = mkWhiskerPath H (α.trans β)}
/-- Basic whisker set `([α]_H, U)` in `EndpointQuotient x₀ H`. -/
@[expose] def whiskerSet (H : Subgroup (FundamentalGroup X x₀)) {x : X} (α : Path x₀ x)
    (U : Set X) : Set (EndpointQuotient x₀ H) := toWhisker ⁻¹' whiskerSetWh H α U
@[simp] theorem mem_whiskerSetWh_iff {H : Subgroup (FundamentalGroup X x₀)} {x : X}
    {α : Path x₀ x} {U : Set X} {q : WhiskerEndpointSpace x₀ H} :
    q ∈ whiskerSetWh H α U ↔
      ∃ (y : X) (β : Path x y), range β ⊆ U ∧ q = mkWhiskerPath H (α.trans β) := by rfl
@[simp] theorem mem_whiskerSet_iff {H : Subgroup (FundamentalGroup X x₀)} {x : X}
    {α : Path x₀ x} {U : Set X} {q : EndpointQuotient x₀ H} :
    q ∈ whiskerSet H α U ↔ ∃ (y : X) (β : Path x y), range β ⊆ U ∧ q = mkHPath H (α.trans β) := by
  simp only [whiskerSet, mem_preimage, mem_whiskerSetWh_iff]
  exact exists_congr fun y ↦ exists_congr fun β ↦ and_congr_right fun _ ↦
    by rw [← ofWhisker.apply_eq_iff_eq, ofWhisker_toWhisker, ofWhisker_mkWhiskerPath]
theorem mem_whiskerSetWh_self (H : Subgroup (FundamentalGroup X x₀)) {x : X} (α : Path x₀ x)
    {U : Set X} (hx : x ∈ U) : mkWhiskerPath H α ∈ whiskerSetWh H α U :=
  ⟨x, Path.refl x, by rintro _ ⟨_, rfl⟩; exact hx,
    (mkWhiskerPath_eq_of_homotopic H (Path.Homotopic.trans_refl α)).symm⟩
theorem whiskerSetWh_congr {H : Subgroup (FundamentalGroup X x₀)} {x : X} {α α' : Path x₀ x}
    (h : mkWhiskerPath H α = mkWhiskerPath H α') (U : Set X) :
    whiskerSetWh H α U = whiskerSetWh H α' U := by
  ext q; simp only [mem_whiskerSetWh_iff]
  exact exists_congr fun y ↦ exists_congr fun β ↦ and_congr_right fun _ ↦
    by rw [mkWhiskerPath_trans_congr h β]
theorem whiskerSetWh_subset_of_trans (H : Subgroup (FundamentalGroup X x₀)) {x y : X}
    (α : Path x₀ x) (β : Path x y) {U V : Set X} (hβ : range β ⊆ U) (hVU : V ⊆ U) :
    whiskerSetWh H (α.trans β) V ⊆ whiskerSetWh H α U := by
  rintro _ ⟨z, γ, hγ, rfl⟩
  refine ⟨z, β.trans γ, ?_, mkWhiskerPath_eq_of_homotopic H (Path.Homotopic.trans_assoc α β γ)⟩
  rw [Path.trans_range]; exact union_subset hβ (hγ.trans hVU)
instance instTopologicalSpaceWhiskerEndpointSpace (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) :
    TopologicalSpace (WhiskerEndpointSpace x₀ H) :=
  TopologicalSpace.generateFrom
    {B | ∃ (x : X) (α : Path x₀ x) (U : Set X), IsOpen U ∧ x ∈ U ∧ B = whiskerSetWh H α U}
/-- Spanier's whisker topology on `EndpointQuotient x₀ H`. -/
@[expose, instance_reducible]
def whiskerTopology (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) :
    TopologicalSpace (EndpointQuotient x₀ H) := TopologicalSpace.induced toWhisker inferInstance
theorem isOpen_whiskerTopology_iff {H : Subgroup (FundamentalGroup X x₀)}
    {S : Set (EndpointQuotient x₀ H)} :
    IsOpen[whiskerTopology x₀ H] S ↔ IsOpen (ofWhisker (x₀ := x₀) (H := H) ⁻¹' S) := by
  let _ := whiskerTopology x₀ H
  have hind : IsInducing (toWhisker (x₀ := x₀) (H := H)) := ⟨rfl⟩
  rw [hind.isOpen_iff]
  refine ⟨fun ⟨T, hT, hpre⟩ ↦ ?_, fun hS ↦ ⟨ofWhisker ⁻¹' S, hS, by ext q; simp⟩⟩
  subst hpre; convert hT using 1; ext p; simp
theorem isOpen_whiskerSetWh {H : Subgroup (FundamentalGroup X x₀)} {x : X} (α : Path x₀ x)
    {U : Set X} (hU : IsOpen U) (hx : x ∈ U) : IsOpen (whiskerSetWh H α U) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, α, U, hU, hx, rfl⟩
theorem isTopologicalBasis_whiskerWh (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) :
    TopologicalSpace.IsTopologicalBasis {B : Set (WhiskerEndpointSpace x₀ H) |
        ∃ (x : X) (α : Path x₀ x) (U : Set X), IsOpen U ∧ x ∈ U ∧ B = whiskerSetWh H α U} := by
  refine ⟨?_, ?_, rfl⟩
  · rintro _ ⟨x₁, α₁, U₁, hU₁, _, rfl⟩ _ ⟨x₂, α₂, U₂, hU₂, _, rfl⟩
      q ⟨⟨y₁, β₁, hβ₁, rfl⟩, ⟨y₂, β₂, hβ₂, hq₂⟩⟩
    obtain rfl : y₁ = y₂ := by simpa using congrArg endpointProjWh hq₂
    have hy₁ : y₁ ∈ U₁ ∩ U₂ := ⟨β₁.target ▸ hβ₁ (mem_range_self 1),
      β₂.target ▸ hβ₂ (mem_range_self 1)⟩
    refine ⟨whiskerSetWh H (α₁.trans β₁) (U₁ ∩ U₂),
      ⟨y₁, α₁.trans β₁, U₁ ∩ U₂, hU₁.inter hU₂, hy₁, rfl⟩, mem_whiskerSetWh_self H _ hy₁,
      subset_inter (whiskerSetWh_subset_of_trans H α₁ β₁ hβ₁ inter_subset_left) ?_⟩
    rw [whiskerSetWh_congr hq₂]; exact whiskerSetWh_subset_of_trans H α₂ β₂ hβ₂ inter_subset_right
  · rw [sUnion_eq_univ_iff]; intro p; obtain ⟨x, α, rfl⟩ := exists_mkWhiskerPath_eq H p
    exact ⟨whiskerSetWh H α univ, ⟨x, α, univ, isOpen_univ, mem_univ x, rfl⟩,
      mem_whiskerSetWh_self H α (mem_univ x)⟩
theorem hasBasis_nhds_mkWhiskerPath_open (H : Subgroup (FundamentalGroup X x₀)) {x : X}
    (α : Path x₀ x) :
    (𝓝 (mkWhiskerPath H α)).HasBasis (fun U : Set X ↦ IsOpen U ∧ x ∈ U)
      (fun U ↦ whiskerSetWh H α U) := by
  rw [Filter.hasBasis_iff]; intro S; constructor
  · intro hS
    obtain ⟨_, ⟨x', α', U, hU, _, rfl⟩, hmem, hBS⟩ :=
      (isTopologicalBasis_whiskerWh x₀ H).mem_nhds_iff.mp hS
    obtain ⟨y, β, hβ, h_eq⟩ := mem_whiskerSetWh_iff.mp hmem
    obtain rfl : x = y := by simpa using congrArg endpointProjWh h_eq
    refine ⟨U, ⟨hU, β.target ▸ hβ (mem_range_self 1)⟩, subset_trans ?_ hBS⟩
    rw [whiskerSetWh_congr h_eq]; exact whiskerSetWh_subset_of_trans H α' β hβ Subset.rfl
  · rintro ⟨U, ⟨hU, hxU⟩, hUS⟩
    exact Filter.mem_of_superset
      ((isOpen_whiskerSetWh α hU hxU).mem_nhds (mem_whiskerSetWh_self H α hxU)) hUS
@[fun_prop] theorem continuous_endpointProjWh (H : Subgroup (FundamentalGroup X x₀)) :
    Continuous (endpointProjWh (x₀ := x₀) (H := H)) := by
  rw [continuous_iff_continuousAt]; intro p; obtain ⟨x, α, rfl⟩ := exists_mkWhiskerPath_eq H p
  rw [ContinuousAt, endpointProjWh_mkWhiskerPath,
    (hasBasis_nhds_mkWhiskerPath_open H α).tendsto_left_iff]
  intro U hU; obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hU
  refine ⟨V, ⟨hV, hxV⟩, fun q hq ↦ ?_⟩; obtain ⟨y, β, hβ, rfl⟩ := mem_whiskerSetWh_iff.mp hq
  rw [endpointProjWh_mkWhiskerPath]; exact hVU (β.target ▸ hβ (mem_range_self 1))
theorem image_endpointProjWh_whiskerSetWh (H : Subgroup (FundamentalGroup X x₀)) {x : X}
    (α : Path x₀ x) (U : Set X) :
    endpointProjWh '' whiskerSetWh H α U = pathComponentIn U x := by
  ext y; simp only [mem_image, mem_whiskerSetWh_iff]; refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨_, ⟨z, β, hβ, rfl⟩, rfl⟩
    rw [endpointProjWh_mkWhiskerPath]; exact ⟨β, fun t ↦ hβ (mem_range_self t)⟩
  · have ⟨β, hβ⟩ : JoinedIn U x y := hy
    exact ⟨mkWhiskerPath H (α.trans β), ⟨y, β, range_subset_iff.mpr hβ, rfl⟩,
      endpointProjWh_mkWhiskerPath H _⟩
theorem isOpenMap_endpointProjWh [LocallyPathConnectedSpace X]
    (H : Subgroup (FundamentalGroup X x₀)) : IsOpenMap (endpointProjWh (x₀ := x₀) (H := H)) := by
  intro O hO; rw [(isTopologicalBasis_whiskerWh x₀ H).isOpen_iff] at hO
  rw [isOpen_iff_forall_mem_open]; rintro _ ⟨p, hpO, rfl⟩
  obtain ⟨_, ⟨x, α, U, hU, _, rfl⟩, hpB, hBO⟩ := hO p hpO
  refine ⟨pathComponentIn U x, ?_, hU.pathComponentIn x, ?_⟩
  · rw [← image_endpointProjWh_whiskerSetWh H α U]; exact image_mono hBO
  · rw [← image_endpointProjWh_whiskerSetWh H α U]; exact mem_image_of_mem _ hpB
/-- Standard path lift of `α : Path x y` in `WhiskerEndpointSpace x₀ H` starting at `[γ]_H`. -/
def whiskerLiftPath (H : Subgroup (FundamentalGroup X x₀)) {x y : X}
    (γ : Path x₀ x) (α : Path x y) :
    Path (mkWhiskerPath H γ) (mkWhiskerPath H (γ.trans α)) where
  toFun t := mkWhiskerPath H ((γ.cast rfl α.source).trans (α.subpath 0 t))
  continuous_toFun := by
    rw [continuous_iff_continuousAt]; intro t₀
    rw [ContinuousAt, (hasBasis_nhds_mkWhiskerPath_open H _).tendsto_right_iff]
    rintro U ⟨hU, ht₀U⟩
    obtain ⟨c, d, ht₀cd, hcd_nhds, hcd_sub⟩ :=
      exists_Icc_mem_subset_of_mem_nhds ((hU.preimage α.continuous).mem_nhds ht₀U)
    refine Filter.mem_of_superset hcd_nhds fun t ht ↦ mem_whiskerSetWh_iff.mpr
      ⟨α t, α.subpath t₀ t, ?_, mkWhiskerPath_eq_of_homotopic H
        (((Path.Homotopic.trans_assoc _ _ _).trans
          ((Path.Homotopic.refl _).hcomp (Path.Homotopic.subpath_trans_subpath α 0 t₀ t))).symm)⟩
    rw [Path.range_subpath]; exact image_subset_iff.mpr ((uIcc_subset_Icc ht₀cd ht).trans hcd_sub)
  source' := by
    rw [Path.subpath_self]
    exact (mkWhiskerPath_eq_of_homotopic H (Path.Homotopic.trans_refl _)).trans
      (mkWhiskerPath_cast H γ α.source)
  target' := by
    have heq : (γ.cast rfl α.source).trans (α.subpath 0 1) =
        (γ.trans α).cast rfl α.target := by ext s; simp [Path.trans_apply]
    rw [heq, mkWhiskerPath_cast]
@[simp] theorem endpointProjWh_whiskerLiftPath (H : Subgroup (FundamentalGroup X x₀)) {x y : X}
    (γ : Path x₀ x) (α : Path x y) (t : I) :
    endpointProjWh (whiskerLiftPath H γ α t) = α t :=
  endpointProjWh_mkWhiskerPath H ((γ.cast rfl α.source).trans (α.subpath 0 t))
theorem whiskerLiftPath_mem_whiskerSetWh (H : Subgroup (FundamentalGroup X x₀)) {x y : X}
    (γ : Path x₀ x) (α : Path x y) {U : Set X} (hα : range α ⊆ U) (t : I) :
    whiskerLiftPath H γ α t ∈ whiskerSetWh H γ U := by
  rw [mem_whiskerSetWh_iff]; refine ⟨α t, (α.subpath 0 t).cast α.source.symm rfl, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩; exact hα (mem_range_self _)
  · refine congrArg (mkWhiskerPath H) ?_; ext s; simp [Path.trans_apply]
instance instPathConnectedSpaceWhiskerEndpointSpace (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    PathConnectedSpace (WhiskerEndpointSpace x₀ H) := by
  refine PathConnectedSpace.mk ⟨mkWhiskerPath H (Path.refl x₀)⟩ fun p q ↦ ?_
  obtain ⟨x, α, rfl⟩ := exists_mkWhiskerPath_eq H p
  obtain ⟨y, β, rfl⟩ := exists_mkWhiskerPath_eq H q
  have hα := mkWhiskerPath_eq_of_homotopic H (Path.Homotopic.refl_trans α)
  have hβ := mkWhiskerPath_eq_of_homotopic H (Path.Homotopic.refl_trans β)
  exact ⟨((whiskerLiftPath H (Path.refl x₀) α).cast rfl hα.symm).symm.trans
    ((whiskerLiftPath H (Path.refl x₀) β).cast rfl hβ.symm)⟩
instance instLocallyPathConnectedSpaceWhiskerEndpointSpace (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) :
    LocallyPathConnectedSpace (WhiskerEndpointSpace x₀ H) := by
  refine LocallyPathConnectedSpace.of_bases
    (p := fun q (S : Set (WhiskerEndpointSpace x₀ H)) ↦ S ∈ 𝓝 q ∧ IsOpen S ∧ IsPathConnected S)
    (s := fun _ S ↦ S) (fun q ↦ ?_) (fun _ _ h ↦ h.2.2)
  obtain ⟨x, α, rfl⟩ := exists_mkWhiskerPath_eq H q
  refine (hasBasis_nhds_mkWhiskerPath_open H α).to_hasBasis (fun U ⟨hU, hxU⟩ ↦ ⟨whiskerSetWh H α U,
      ⟨(isOpen_whiskerSetWh α hU hxU).mem_nhds (mem_whiskerSetWh_self H α hxU),
        isOpen_whiskerSetWh α hU hxU, mkWhiskerPath H α, mem_whiskerSetWh_self H α hxU,
        fun r hr ↦ let ⟨_, β, hβ, hr_eq⟩ := mem_whiskerSetWh_iff.mp hr
          hr_eq ▸ ⟨whiskerLiftPath H α β, whiskerLiftPath_mem_whiskerSetWh H α β hβ⟩⟩,
      Subset.rfl⟩)
    fun S ⟨hS, _, _⟩ ↦ (hasBasis_nhds_mkWhiskerPath_open H α).mem_iff.mp hS
private lemma homotopic_deformTerminal_trans {v : X} (γ : BasedPath x₀)
    (δ : Path (BasedPath.endpoint γ) v) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    ((BasedPath.deformTerminal γ δ ha hab hb).toPath.cast rfl
      (BasedPath.endpoint_deformTerminal γ δ ha hab hb).symm).Homotopic (γ.toPath.trans δ) := by
  let A : ℝ → ℝ := fun r ↦ (1 - r) * a; let B : ℝ → ℝ := fun r ↦ (1 - r) * b + r * (1 / 2)
  have hlin : ∀ {u : ℝ}, 0 < u → ∀ r : I, 0 < (1 - (r : ℝ)) * u + (r : ℝ) * (1 / 2) := fun hu r ↦ by
    rcases eq_or_lt_of_le r.2.1 with hr_eq | hr_pos
    · rw [← hr_eq]; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr r.2.2) hu.le) (by linarith)
  have hBA_pos : ∀ r : I, 0 < B r - A r := fun r ↦ by
    have : B r - A r = (1 - (r : ℝ)) * (b - a) + (r : ℝ) * (1 / 2) := by dsimp [A, B]; ring
    rw [this]; exact hlin (sub_pos.mpr hab) r
  have h1B_pos : ∀ r : I, 0 < 1 - B r := fun r ↦ by
    have : 1 - B r = (1 - (r : ℝ)) * (1 - b) + (r : ℝ) * (1 / 2) := by dsimp [B]; ring
    rw [this]; exact hlin (sub_pos.mpr hb) r
  let K : I × I → X := fun rs ↦
    let r := (rs.1 : ℝ); let s := (rs.2 : ℝ)
    if s ≤ A r then γ.toPath.extend s
    else if s ≤ B r then γ.toPath.extend (A r + (s - A r) / (B r - A r) * (1 - A r))
    else δ.extend ((s - B r) / (1 - B r))
  refine Path.homotopic_of_continuous_square K ?_ ?_ ?_ ?_ ?_
  · refine Continuous.if_le (by fun_prop) ?_ (by fun_prop) (by fun_prop) fun rs hrs ↦ ?_
    · refine Continuous.if_le (γ.toPath.continuous_extend.comp (Continuous.add (by fun_prop)
          (Continuous.mul (Continuous.div (by fun_prop) (by fun_prop)
            fun rs ↦ (hBA_pos rs.1).ne') (by fun_prop))))
        (δ.continuous_extend.comp (Continuous.div (by fun_prop) (by fun_prop)
          fun rs ↦ (h1B_pos rs.1).ne'))
        (by fun_prop) (by fun_prop) fun rs hrs ↦ ?_
      change (rs.2 : ℝ) = B rs.1 at hrs
      rw [hrs, div_self (hBA_pos rs.1).ne', one_mul, add_sub_cancel, sub_self, zero_div,
        Path.extend_one, Path.extend_zero]
    · change (rs.2 : ℝ) = A rs.1 at hrs; rw [hrs, sub_self, zero_div, zero_mul, add_zero,
        ite_eq_left_iff.mpr fun h ↦ absurd (sub_pos.mp (hBA_pos rs.1)).le h]
  · intro s; simp only [K, Set.Icc.coe_zero, A, B, sub_zero, one_mul, zero_mul, add_zero]
    by_cases hsa : (s : ℝ) ≤ a
    · simp only [hsa, ↓reduceIte, Path.cast_coe, BasedPath.toPath_apply,
        BasedPath.deformTerminal_apply_of_le γ δ ha hab hb hsa]
      exact γ.toPath.extend_apply s.2
    · rw [not_le] at hsa; by_cases hsb : (s : ℝ) ≤ b
      · simp [not_le.mpr hsa, hsb, BasedPath.deformTerminal_apply_of_lt_of_le γ δ ha hab hb hsa hsb]
      · simp [not_le.mpr hsa, hsb,
          BasedPath.deformTerminal_apply_of_lt γ δ ha hab hb (not_le.mp hsb)]
  · intro s; rw [← (γ.toPath.trans δ).extend_apply s.2]
    simp only [K, Set.Icc.coe_one, A, B, sub_self, zero_mul, one_mul, zero_add]
    by_cases hs0 : (s : ℝ) ≤ 0
    · simp [le_antisymm hs0 s.2.1]
    · by_cases hs2 : (s : ℝ) ≤ 1 / 2
      · simp only [hs0, ↓reduceIte, hs2, Path.extend_trans_of_le_half _ _ hs2]; congr 1; ring
      · simp only [hs0, ↓reduceIte, hs2, Path.extend_trans_of_half_le _ _ (not_le.mp hs2).le]
        congr 1; ring
  · intro r; have hA0 : (0 : ℝ) ≤ A r := mul_nonneg (sub_nonneg.mpr r.2.2) ha
    change (if (0 : ℝ) ≤ A r then γ.toPath.extend 0 else _) = x₀
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hA0 h, Path.extend_zero]
  · intro r; have hB1 : B r < 1 := sub_pos.mp (h1B_pos r)
    simp [K, not_le.mpr ((sub_pos.mp (hBA_pos r)).trans hB1), not_le.mpr hB1,
      div_self (h1B_pos r).ne']
private lemma exists_open_deform_nhds (γ : BasedPath x₀) {W : Set C(I, X)}
    (hW : W ∈ 𝓝 (γ : C(I, X))) :
    ∃ O : Set X, IsOpen O ∧ BasedPath.endpoint γ ∈ O ∧
      ∀ (v : X) (δ : Path (BasedPath.endpoint γ) v), range δ ⊆ O →
        ∃ (η : BasedPath x₀) (hend : BasedPath.endpoint η = v),
          (η : C(I, X)) ∈ W ∧ (η.toPath.cast rfl hend.symm).Homotopic (γ.toPath.trans δ) := by
  obtain ⟨S, hS_fin, hS, hSW⟩ := ContinuousMap.mem_nhds_iff.mp hW
  let O : Set X := ⋂ KU ∈ S, ⋂ (_ : (1 : I) ∈ KU.1), KU.2
  have hO : IsOpen O :=
    hS_fin.isOpen_biInter fun KU hKU ↦ isOpen_iInter_of_finite fun _ ↦ (hS KU.1 KU.2 hKU).2.1
  have hγO : BasedPath.endpoint γ ∈ O := by
    simp only [O, mem_iInter]; exact fun KU hKU h1 ↦ (hS KU.1 KU.2 hKU).2.2 h1
  have hN : γ ⁻¹' O ∩ ⋂ KU ∈ S, ⋂ (_ : (1 : I) ∉ KU.1), KU.1ᶜ ∈ 𝓝 (1 : I) :=
    Filter.inter_mem ((hO.preimage (map_continuous γ)).mem_nhds hγO)
      ((hS_fin.isOpen_biInter fun KU hKU ↦ isOpen_iInter_of_finite fun _ ↦
        (hS KU.1 KU.2 hKU).1.isClosed.isOpen_compl).mem_nhds (by simp))
  obtain ⟨a₀, ⟨-, ha₀⟩, hIoc⟩ := exists_Ioc_subset_of_mem_nhds' hN (show (0 : I) < 1 by simp)
  have ha₀' : (a₀ : ℝ) < 1 := ha₀; have ha : 0 ≤ ((a₀ : ℝ) + 1) / 2 := by linarith [a₀.2.1]
  have hab : ((a₀ : ℝ) + 1) / 2 < (((a₀ : ℝ) + 1) / 2 + 1) / 2 := by linarith
  have hb : (((a₀ : ℝ) + 1) / 2 + 1) / 2 < 1 := by linarith
  refine ⟨O, hO, hγO, fun v δ hδ ↦ ⟨BasedPath.deformTerminal γ δ ha hab hb,
    BasedPath.endpoint_deformTerminal γ δ ha hab hb, hSW fun K U hKU t ht ↦ ?_,
    homotopic_deformTerminal_trans γ δ ha hab hb⟩⟩
  by_cases hta : (t : ℝ) ≤ ((a₀ : ℝ) + 1) / 2
  · change (BasedPath.deformTerminal γ δ ha hab hb) t ∈ U
    rw [BasedPath.deformTerminal_apply_of_le γ δ ha hab hb hta]; exact (hS K U hKU).2.2 ht
  · rw [not_le] at hta; have htIoc : t ∈ Ioc a₀ 1 := ⟨show (a₀ : ℝ) < t by linarith, t.2.2⟩
    have h1K : (1 : I) ∈ K := by
      by_contra h1K; exact mem_iInter.1 (mem_iInter₂.1 (hIoc htIoc).2 (K, U) hKU) h1K ht
    refine ((biInter_subset_of_mem hKU).trans (iInter_subset _ h1K))
      (BasedPath.deformTerminal_apply_mem_of_lt γ δ ha hab hb (fun s hs ↦ ?_) hδ hta)
    rw [Path.extend_apply _ ⟨ha.trans hs.1, hs.2⟩]
    exact (hIoc ⟨show (a₀ : ℝ) < s by linarith [hs.1], hs.2⟩).1
/-- The comparison map `WhiskerEndpointSpace x₀ H → TopEndpointSpace x₀ H` is continuous. -/
@[fun_prop] theorem continuous_toTop_comp_ofWhisker (H : Subgroup (FundamentalGroup X x₀)) :
    Continuous (fun p : WhiskerEndpointSpace x₀ H ↦ toTop (ofWhisker p)) := by
  rw [continuous_def]; intro V hV; rw [isOpen_iff_mem_nhds]; intro p hp
  obtain ⟨γ, hγ⟩ := surjective_mkH H (ofWhisker p)
  have hp_eq : p = mkWhiskerPath H γ.toPath := by rw [← toWhisker_ofWhisker p, ← hγ]; rfl
  have hpV : mkTop H γ ∈ V := by simpa [mkTop, hγ] using hp
  obtain ⟨W, hW, hWV⟩ := (mem_nhds_subtype {η : C(I, X) | η 0 = x₀} γ _).mp
    ((hV.preimage (continuous_mkTop H)).mem_nhds hpV)
  obtain ⟨O, hO_open, hγO, hdef⟩ := exists_open_deform_nhds γ hW; rw [hp_eq]
  refine (hasBasis_nhds_mkWhiskerPath_open H γ.toPath).mem_iff.mpr ⟨O, ⟨hO_open, hγO⟩, ?_⟩
  rintro _ ⟨v, δ, hδ, rfl⟩; obtain ⟨η, hend, hηW, hhom⟩ := hdef v δ hδ
  have heq_end := hend.trans (BasedPath.endpoint_ofPath (γ.toPath.trans δ)).symm
  have hcast : (BasedPath.ofPath (γ.toPath.trans δ)).toPath =
      (γ.toPath.trans δ).cast rfl (BasedPath.endpoint_ofPath _) := by ext s; rfl
  have h_eq : mkTop H η = toTop (mkHPath H (γ.toPath.trans δ)) := mkTop_eq_iff.mpr ⟨heq_end, by
    rw [loopOfPair_eq_one_iff.mpr (hcast ▸ hhom.pathCast rfl _)]; exact H.one_mem⟩
  change toTop (mkHPath H (γ.toPath.trans δ)) ∈ V; exact h_eq ▸ hWV hηW
/-- Every set open in `topTopology x₀ H` is open in `whiskerTopology x₀ H`. -/
theorem isOpen_whisker_of_isOpen_top {H : Subgroup (FundamentalGroup X x₀)}
    {V : Set (EndpointQuotient x₀ H)} (hV : IsOpen[topTopology x₀ H] V) :
    IsOpen[whiskerTopology x₀ H] V := by
  have hopen : IsOpen (ofTop (x₀ := x₀) (H := H) ⁻¹' V) := ⟨V, hV, rfl⟩
  let _ := whiskerTopology x₀ H
  convert isOpen_induced (hopen.preimage (continuous_toTop_comp_ofWhisker H)) using 1; ext q; simp
/-- Spanier's whisker topology is unconditionally finer (`≤`) than `topTopology x₀ H`. -/
theorem whiskerTopology_le_topTopology (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) :
    whiskerTopology x₀ H ≤ topTopology x₀ H := fun _ hV ↦ isOpen_whisker_of_isOpen_top hV
/-- Equality `whiskerTopology x₀ H = topTopology x₀ H` holds iff `mkWhisker H` is continuous. -/
theorem whiskerTopology_eq_topTopology_iff (H : Subgroup (FundamentalGroup X x₀)) :
    whiskerTopology x₀ H = topTopology x₀ H ↔ Continuous (mkWhisker (x₀ := x₀) H) := by
  refine ⟨fun h ↦ ?_, fun hcont ↦ le_antisymm (whiskerTopology_le_topTopology x₀ H) ?_⟩
  · rw [continuous_def]; intro s hs
    have hs' : IsOpen[whiskerTopology x₀ H] (toWhisker ⁻¹' s) := ⟨s, hs, rfl⟩
    rw [h] at hs'; exact hs'
  · rintro _ ⟨t, ht, rfl⟩; exact ht.preimage hcont
end WhiskerEndpointSpace

/-! ### Fibers and topologized fundamental groups (`π₁^qtop` and `π₁^wh`) -/

section FibersAndGroups
variable {X : Type*} [TopologicalSpace X]
/-- Subspace fiber `(p_H⁻¹(x))^wh` of `endpointProjWh` over `x : X`. -/
abbrev WhiskerFiber (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) (x : X) : Type _ :=
  endpointProjWh (x₀ := x₀) (H := H) ⁻¹' {x}
/-- Subspace fiber `(p_H⁻¹(x))^top` of `endpointProjTop` over `x : X`. -/
abbrev TopFiber (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) (x : X) : Type _ :=
  endpointProjTop (x₀ := x₀) (H := H) ⁻¹' {x}
/-- Construct an element of `WhiskerFiber x₀ H x` from `α : Path x₀ x`. -/
@[expose] def mkWhiskerFiber {x₀ x : X} (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) :
    WhiskerFiber x₀ H x := ⟨mkWhiskerPath H α, endpointProjWh_mkWhiskerPath H α⟩
/-- Construct an element of `TopFiber x₀ H x` from `α : Path x₀ x`. -/
@[expose] def mkTopFiber {x₀ x : X} (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x) :
    TopFiber x₀ H x := ⟨mkTopPath H α, endpointProjTop_mkTopPath H α⟩
@[simp] theorem coe_mkWhiskerFiber {x₀ x : X} (H : Subgroup (FundamentalGroup X x₀))
    (α : Path x₀ x) : (mkWhiskerFiber H α : WhiskerEndpointSpace x₀ H) = mkWhiskerPath H α := by rfl
@[simp] theorem mkWhiskerFiber_eq_iff {x₀ x : X} {H : Subgroup (FundamentalGroup X x₀)}
    {α β : Path x₀ x} : mkWhiskerFiber H α = mkWhiskerFiber H β ↔ loopOfPair α β ∈ H := by
  rw [Subtype.ext_iff, coe_mkWhiskerFiber, coe_mkWhiskerFiber, mkWhiskerPath_eq_iff]
theorem mkWhiskerFiber_eq_of_homotopic {x₀ x : X} (H : Subgroup (FundamentalGroup X x₀))
    {α β : Path x₀ x} (h : α.Homotopic β) : mkWhiskerFiber H α = mkWhiskerFiber H β :=
  Subtype.ext (mkWhiskerPath_eq_of_homotopic H h)
@[simp] theorem coe_mkTopFiber {x₀ x : X} (H : Subgroup (FundamentalGroup X x₀))
    (α : Path x₀ x) : (mkTopFiber H α : TopEndpointSpace x₀ H) = mkTopPath H α := by rfl
@[simp] theorem mkTopFiber_eq_iff {x₀ x : X} {H : Subgroup (FundamentalGroup X x₀)}
    {α β : Path x₀ x} : mkTopFiber H α = mkTopFiber H β ↔ loopOfPair α β ∈ H := by
  rw [Subtype.ext_iff, coe_mkTopFiber, coe_mkTopFiber, mkTopPath_eq_iff]
theorem exists_mkTopFiber_eq {x₀ x : X} (H : Subgroup (FundamentalGroup X x₀))
    (q : TopFiber x₀ H x) : ∃ α : Path x₀ x, q = mkTopFiber H α := by
  obtain ⟨y, α, h⟩ := exists_mkHPath_eq H (ofTop q.1)
  have hq : q.1 = mkTopPath H α := by rw [← toTop_ofTop q.1, h]; rfl
  obtain rfl : y = x := by
    have := q.2; rwa [mem_preimage, mem_singleton_iff, hq, endpointProjTop_mkTopPath] at this
  exact ⟨α, Subtype.ext hq⟩
theorem endpointProj_ofWhisker {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (p : WhiskerEndpointSpace x₀ H) : endpointProj (ofWhisker p) = endpointProjWh p := by rfl
theorem exists_mkWhiskerFiber_eq {x₀ x : X} (H : Subgroup (FundamentalGroup X x₀))
    (q : WhiskerFiber x₀ H x) : ∃ α : Path x₀ x, q = mkWhiskerFiber H α := by
  obtain ⟨y, α, hq⟩ := exists_mkWhiskerPath_eq H q.1
  obtain rfl : y = x := by
    have := q.2; rwa [mem_preimage, mem_singleton_iff, hq, endpointProjWh_mkWhiskerPath] at this
  exact ⟨α, Subtype.ext hq⟩
/-- Basic open neighborhood in `WhiskerFiber x₀ H x` of classes `mkWhiskerFiber H (α * β)`. -/
@[expose] def whiskerFiberSet {x₀ x : X} (H : Subgroup (FundamentalGroup X x₀)) (α : Path x₀ x)
    (U : Set X) : Set (WhiskerFiber x₀ H x) :=
  {q | ∃ β : Path x x, range β ⊆ U ∧ q = mkWhiskerFiber H (α.trans β)}
@[simp] theorem mem_whiskerFiberSet_iff {x₀ x : X} {H : Subgroup (FundamentalGroup X x₀)}
    {α : Path x₀ x} {U : Set X} {q : WhiskerFiber x₀ H x} :
    q ∈ whiskerFiberSet H α U ↔ ∃ β : Path x x, range β ⊆ U ∧ q = mkWhiskerFiber H (α.trans β) :=
  by rfl
@[simp] theorem preimage_val_whiskerSetWh {x₀ x : X} (H : Subgroup (FundamentalGroup X x₀))
    (α : Path x₀ x) (U : Set X) :
    (Subtype.val : WhiskerFiber x₀ H x → WhiskerEndpointSpace x₀ H) ⁻¹' whiskerSetWh H α U =
      whiskerFiberSet H α U := by
  ext q; simp only [mem_preimage, mem_whiskerSetWh_iff, mem_whiskerFiberSet_iff]; constructor
  · rintro ⟨y, β, hβ, hq⟩
    obtain rfl : y = x := by
      have := q.2; rwa [mem_preimage, mem_singleton_iff, hq, endpointProjWh_mkWhiskerPath] at this
    exact ⟨β, hβ, Subtype.ext hq⟩
  · rintro ⟨β, hβ, rfl⟩; exact ⟨x, β, hβ, rfl⟩
theorem isOpen_whiskerFiberSet {x₀ x : X} {H : Subgroup (FundamentalGroup X x₀)} (α : Path x₀ x)
    {U : Set X} (hU : IsOpen U) (hx : x ∈ U) : IsOpen (whiskerFiberSet H α U) := by
  rw [← preimage_val_whiskerSetWh]
  exact (isOpen_whiskerSetWh α hU hx).preimage continuous_subtype_val
theorem hasBasis_nhds_mkWhiskerFiber_open {x₀ x : X} (H : Subgroup (FundamentalGroup X x₀))
    (α : Path x₀ x) :
    (𝓝 (mkWhiskerFiber H α)).HasBasis (fun U : Set X ↦ IsOpen U ∧ x ∈ U)
      (fun U ↦ whiskerFiberSet H α U) := by
  rw [nhds_subtype_eq_comap]
  exact ((hasBasis_nhds_mkWhiskerPath_open H α).comap Subtype.val).congr
    (fun _ ↦ Iff.rfl) fun U _ ↦ preimage_val_whiskerSetWh H α U
variable (X) in
/-- The compact-open quotient topology on `FundamentalGroup X x₀` (`π₁^qtop(X, x₀)`). -/
@[expose, instance_reducible] def qtopTopology (x₀ : X) :
    TopologicalSpace (FundamentalGroup X x₀) :=
  TopologicalSpace.coinduced (loopToFundamentalGroup (x₀ := x₀)) inferInstance
theorem isOpen_qtopTopology_iff {x₀ : X} {S : Set (FundamentalGroup X x₀)} :
    IsOpen[qtopTopology X x₀] S ↔ IsOpen (loopToFundamentalGroup ⁻¹' S) := isOpen_coinduced
theorem isClosed_qtopTopology_iff {x₀ : X} {S : Set (FundamentalGroup X x₀)} :
    IsClosed[qtopTopology X x₀] S ↔ IsClosed (loopToFundamentalGroup ⁻¹' S) := isClosed_coinduced
variable (X) in
/-- Fundamental group equipped with the compact-open quotient topology (`π₁^qtop(X, x₀)`). -/
@[ext] structure QTopFundamentalGroup (x₀ : X) where
  /-- Wrap an element of `FundamentalGroup X x₀`. -/
  mk ::
  /-- Underlying fundamental-group element. -/
  val : FundamentalGroup X x₀
instance instGroupQTopFundamentalGroup (x₀ : X) : Group (QTopFundamentalGroup X x₀) where
  mul a b := ⟨a.val * b.val⟩; one := ⟨1⟩; inv a := ⟨a.val⁻¹⟩
  mul_assoc a b c := QTopFundamentalGroup.ext (mul_assoc a.val b.val c.val)
  one_mul a := QTopFundamentalGroup.ext (one_mul a.val)
  mul_one a := QTopFundamentalGroup.ext (mul_one a.val)
  inv_mul_cancel a := QTopFundamentalGroup.ext (inv_mul_cancel a.val)
/-- Canonical group isomorphism `FundamentalGroup X x₀ ≃* QTopFundamentalGroup X x₀`. -/
@[expose] def toQTop {x₀ : X} : FundamentalGroup X x₀ ≃* QTopFundamentalGroup X x₀ :=
  ⟨⟨QTopFundamentalGroup.mk, QTopFundamentalGroup.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Canonical group isomorphism `QTopFundamentalGroup X x₀ ≃* FundamentalGroup X x₀`. -/
@[expose] def ofQTop {x₀ : X} : QTopFundamentalGroup X x₀ ≃* FundamentalGroup X x₀ := toQTop.symm
@[simp] theorem ofQTop_toQTop {x₀ : X} (g : FundamentalGroup X x₀) : ofQTop (toQTop g) = g := by rfl
@[simp] theorem toQTop_ofQTop {x₀ : X} (g : QTopFundamentalGroup X x₀) : toQTop (ofQTop g) = g := by
  rfl
instance instTopologicalSpaceQTopFundamentalGroup (x₀ : X) :
    TopologicalSpace (QTopFundamentalGroup X x₀) :=
  TopologicalSpace.induced ofQTop (qtopTopology X x₀)
theorem isQuotientMap_toQTop_comp_loop (x₀ : X) :
    IsQuotientMap (toQTop ∘ loopToFundamentalGroup : LoopSpace x₀ → QTopFundamentalGroup X x₀) := by
  refine ⟨⟨?_⟩, toQTop.surjective.comp (surjective_loopToFundamentalGroup x₀)⟩
  ext s; let _ := qtopTopology X x₀; rw [isOpen_induced_iff, isOpen_coinduced]
  refine ⟨fun ⟨_, ht, hts⟩ ↦ hts ▸ ht,
    fun hs ↦ ⟨ofQTop '' s, ?_, ofQTop.injective.preimage_image s⟩⟩
  rw [isOpen_coinduced]; convert hs using 1; ext γ
  exact ⟨fun ⟨x, hx, h⟩ ↦ by cases x; cases h; exact hx, fun h ↦ ⟨_, h, rfl⟩⟩
/-- Canonical bijection `FundamentalGroup X x₀ ⧸ H ≃ WhiskerFiber x₀ H x₀`. -/
def quotientEquivWhiskerFiber (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) :
    (FundamentalGroup X x₀ ⧸ H) ≃ WhiskerFiber x₀ H x₀ := by
  let f : FundamentalGroup X x₀ → WhiskerFiber x₀ H x₀ := fun g ↦
    Quotient.liftOn g.toPath (fun γ ↦ mkWhiskerFiber H γ)
      fun _ _ h ↦ Subtype.ext (mkWhiskerPath_eq_of_homotopic H h)
  have hf_loop : ∀ γ : Path x₀ x₀, f (loopToFundamentalGroup γ) = mkWhiskerFiber H γ := fun _ ↦ rfl
  let F : (FundamentalGroup X x₀ ⧸ H) → WhiskerFiber x₀ H x₀ := fun c ↦
    Quotient.liftOn' c f fun g₁ g₂ hrel ↦ by
      obtain ⟨γ₁, rfl⟩ := surjective_loopToFundamentalGroup x₀ g₁
      obtain ⟨γ₂, rfl⟩ := surjective_loopToFundamentalGroup x₀ g₂
      rw [hf_loop, hf_loop, mkWhiskerFiber_eq_iff]; rw [QuotientGroup.leftRel_apply,
        ← loopOfPair_loops, loopOfPair_symm] at hrel; exact H.inv_mem_iff.mp hrel
  refine Equiv.ofBijective F ⟨fun c₁ c₂ h ↦ ?_, fun q ↦ ?_⟩
  · induction c₁ using Quotient.inductionOn' with | h g₁ =>
    induction c₂ using Quotient.inductionOn' with | h g₂ =>
    obtain ⟨γ₁, rfl⟩ := surjective_loopToFundamentalGroup x₀ g₁
    obtain ⟨γ₂, rfl⟩ := surjective_loopToFundamentalGroup x₀ g₂
    change mkWhiskerFiber H γ₁ = mkWhiskerFiber H γ₂ at h; rw [mkWhiskerFiber_eq_iff] at h
    apply Quotient.sound'; rw [QuotientGroup.leftRel_apply, ← loopOfPair_loops, loopOfPair_symm]
    exact H.inv_mem h
  · obtain ⟨γ, rfl⟩ := exists_mkWhiskerFiber_eq H q
    exact ⟨(loopToFundamentalGroup γ : FundamentalGroup X x₀ ⧸ H), rfl⟩
@[simp] theorem quotientEquivWhiskerFiber_mk {x₀ : X} (H : Subgroup (FundamentalGroup X x₀))
    (γ : Path x₀ x₀) :
    quotientEquivWhiskerFiber x₀ H (loopToFundamentalGroup γ : FundamentalGroup X x₀ ⧸ H) =
      mkWhiskerFiber H γ := by rfl
/-- Canonical bijection identifying `FundamentalGroup X x₀` with `WhiskerFiber x₀ ⊥ x₀`. -/
def fundamentalGroupEquivWhiskerFiberBot (x₀ : X) :
    FundamentalGroup X x₀ ≃ WhiskerFiber x₀ (⊥ : Subgroup (FundamentalGroup X x₀)) x₀ :=
  (Equiv.ofBijective (QuotientGroup.mk : _ → _ ⧸ (⊥ : Subgroup (FundamentalGroup X x₀)))
    ⟨fun _ _ h ↦ inv_mul_eq_one.mp (by simpa [QuotientGroup.eq] using h),
      QuotientGroup.mk_surjective⟩).trans (quotientEquivWhiskerFiber x₀ ⊥)
@[simp] theorem fundamentalGroupEquivWhiskerFiberBot_loop {x₀ : X} (γ : Path x₀ x₀) :
    fundamentalGroupEquivWhiskerFiberBot x₀ (loopToFundamentalGroup γ) = mkWhiskerFiber ⊥ γ := by
  rfl
variable (X) in
/-- Fundamental group equipped with the whisker topology (`π₁^wh(X, x₀)`). -/
@[ext] structure WhiskerFundamentalGroup (x₀ : X) where
  /-- Wrap an element of `FundamentalGroup X x₀`. -/
  mk ::
  /-- Underlying fundamental-group element. -/
  val : FundamentalGroup X x₀
instance instGroupWhiskerFundamentalGroup (x₀ : X) : Group (WhiskerFundamentalGroup X x₀) where
  mul a b := ⟨a.val * b.val⟩; one := ⟨1⟩; inv a := ⟨a.val⁻¹⟩
  mul_assoc a b c := WhiskerFundamentalGroup.ext (mul_assoc a.val b.val c.val)
  one_mul a := WhiskerFundamentalGroup.ext (one_mul a.val)
  mul_one a := WhiskerFundamentalGroup.ext (mul_one a.val)
  inv_mul_cancel a := WhiskerFundamentalGroup.ext (inv_mul_cancel a.val)
/-- Canonical group isomorphism `FundamentalGroup X x₀ ≃* WhiskerFundamentalGroup X x₀`. -/
@[expose] def toWhiskerGroup {x₀ : X} : FundamentalGroup X x₀ ≃* WhiskerFundamentalGroup X x₀ :=
  ⟨⟨WhiskerFundamentalGroup.mk, WhiskerFundamentalGroup.val, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl⟩
/-- Canonical group isomorphism `WhiskerFundamentalGroup X x₀ ≃* FundamentalGroup X x₀`. -/
@[expose] def ofWhiskerGroup {x₀ : X} : WhiskerFundamentalGroup X x₀ ≃* FundamentalGroup X x₀ :=
  toWhiskerGroup.symm
@[simp] theorem ofWhiskerGroup_toWhiskerGroup {x₀ : X} (g : FundamentalGroup X x₀) :
    ofWhiskerGroup (toWhiskerGroup g) = g := by rfl
@[simp] theorem toWhiskerGroup_ofWhiskerGroup {x₀ : X} (g : WhiskerFundamentalGroup X x₀) :
    toWhiskerGroup (ofWhiskerGroup g) = g := by rfl
instance instTopologicalSpaceWhiskerFundamentalGroup (x₀ : X) :
    TopologicalSpace (WhiskerFundamentalGroup X x₀) :=
  TopologicalSpace.induced
    (ofWhiskerGroup.toEquiv.trans (fundamentalGroupEquivWhiskerFiberBot x₀)) inferInstance
variable (X) in
/-- Whisker topology on `FundamentalGroup X x₀` (`π₁^wh(X, x₀)`). -/
@[expose, instance_reducible]
def whiskerGroupTopology (x₀ : X) : TopologicalSpace (FundamentalGroup X x₀) :=
  TopologicalSpace.induced toWhiskerGroup inferInstance
theorem isOpen_whiskerGroupTopology_iff {x₀ : X} {S : Set (FundamentalGroup X x₀)} :
    IsOpen[whiskerGroupTopology X x₀] S ↔ IsOpen (ofWhiskerGroup ⁻¹' S) := by
  let _ := whiskerGroupTopology X x₀
  have hind : IsInducing (toWhiskerGroup (X := X) (x₀ := x₀)) := ⟨rfl⟩
  rw [hind.isOpen_iff]
  refine ⟨fun ⟨T, hT, hpre⟩ ↦ ?_, fun hS ↦ ⟨ofWhiskerGroup ⁻¹' S, hS, by ext g; simp⟩⟩
  subst hpre; convert hT using 1; ext k; simp
theorem isClosed_whiskerGroupTopology_iff {x₀ : X} {S : Set (FundamentalGroup X x₀)} :
    IsClosed[whiskerGroupTopology X x₀] S ↔ IsClosed (ofWhiskerGroup ⁻¹' S) := by
  let _ := whiskerGroupTopology X x₀
  have hind : IsInducing (toWhiskerGroup (X := X) (x₀ := x₀)) := ⟨rfl⟩
  rw [hind.isClosed_iff]
  refine ⟨fun ⟨T, hT, hpre⟩ ↦ ?_, fun hS ↦ ⟨ofWhiskerGroup ⁻¹' S, hS, by ext g; simp⟩⟩
  subst hpre; convert hT using 1; ext k; simp
/-- Canonical homeomorphism `WhiskerFundamentalGroup X x₀ ≃ₜ (p_e⁻¹(x₀))^wh`. -/
def whiskerFundamentalGroupHomeomorphFiberBot (x₀ : X) : WhiskerFundamentalGroup X x₀ ≃ₜ
      (endpointProjWh (x₀ := x₀) (H := (⊥ : Subgroup (FundamentalGroup X x₀))) ⁻¹' {x₀}) := by
  let e := ofWhiskerGroup.toEquiv.trans (fundamentalGroupEquivWhiskerFiberBot x₀)
  have hind : IsInducing e := ⟨rfl⟩
  have hinv : Continuous e.symm := hind.continuous_iff.mpr (by
    have hcomp : e ∘ e.symm = id := funext e.apply_symm_apply; rw [hcomp]; exact continuous_id)
  exact ⟨e, hind.continuous, hinv⟩
@[simp] theorem whiskerFundamentalGroupHomeomorphFiberBot_apply {x₀ : X}
    (g : WhiskerFundamentalGroup X x₀) :
    whiskerFundamentalGroupHomeomorphFiberBot x₀ g =
      fundamentalGroupEquivWhiskerFiberBot x₀ (ofWhiskerGroup g) := by rfl
theorem whiskerFundamentalGroupHomeomorphFiberBot_loop {x₀ : X} (γ : Path x₀ x₀) :
    whiskerFundamentalGroupHomeomorphFiberBot x₀ (toWhiskerGroup (loopToFundamentalGroup γ)) =
      mkWhiskerFiber ⊥ γ := by rfl
/-- Basic whisker neighborhood of `g` in `WhiskerFundamentalGroup X x₀`. -/
@[expose] def whiskerGroupBasisSet {x₀ : X} (g : WhiskerFundamentalGroup X x₀) (U : Set X) :
    Set (WhiskerFundamentalGroup X x₀) :=
  {k | ∃ β : Path x₀ x₀, range β ⊆ U ∧
    ofWhiskerGroup k = loopToFundamentalGroup β * ofWhiskerGroup g}
@[simp] theorem mem_whiskerGroupBasisSet_iff {x₀ : X} {g k : WhiskerFundamentalGroup X x₀}
    {U : Set X} :
    k ∈ whiskerGroupBasisSet g U ↔
      ∃ β : Path x₀ x₀, range β ⊆ U ∧
        ofWhiskerGroup k = loopToFundamentalGroup β * ofWhiskerGroup g := by rfl
theorem preimage_equiv_whiskerFiberSet_bot {x₀ : X} (δ : Path x₀ x₀) (U : Set X) :
    (ofWhiskerGroup.toEquiv.trans (fundamentalGroupEquivWhiskerFiberBot x₀)) ⁻¹'
      whiskerFiberSet (⊥ : Subgroup (FundamentalGroup X x₀)) δ U =
      whiskerGroupBasisSet (toWhiskerGroup (loopToFundamentalGroup δ)) U := by
  ext k; obtain ⟨γ, hγ⟩ := surjective_loopToFundamentalGroup x₀ (ofWhiskerGroup k)
  obtain rfl : k = toWhiskerGroup (loopToFundamentalGroup γ) := ofWhiskerGroup.injective hγ.symm
  change fundamentalGroupEquivWhiskerFiberBot x₀ (loopToFundamentalGroup γ) ∈
    whiskerFiberSet (⊥ : Subgroup (FundamentalGroup X x₀)) δ U ↔ ∃ β : Path x₀ x₀, range β ⊆ U ∧
    loopToFundamentalGroup γ = loopToFundamentalGroup β * loopToFundamentalGroup δ
  rw [fundamentalGroupEquivWhiskerFiberBot_loop]
  simp only [mem_whiskerFiberSet_iff, mkWhiskerFiber_eq_iff, Subgroup.mem_bot,
    loopOfPair_eq_one_iff, ← loopToFundamentalGroup_trans, loopToFundamentalGroup_eq_iff]
theorem hasBasis_nhds_whiskerGroup_open {x₀ : X} (g : WhiskerFundamentalGroup X x₀) :
    (𝓝 g).HasBasis (fun U : Set X ↦ IsOpen U ∧ x₀ ∈ U) (fun U ↦ whiskerGroupBasisSet g U) := by
  obtain ⟨δ, hδ⟩ := surjective_loopToFundamentalGroup x₀ (ofWhiskerGroup g)
  obtain rfl : g = toWhiskerGroup (loopToFundamentalGroup δ) := ofWhiskerGroup.injective hδ.symm
  have hind : IsInducing (ofWhiskerGroup.toEquiv.trans (fundamentalGroupEquivWhiskerFiberBot x₀)) :=
    ⟨rfl⟩
  rw [hind.nhds_eq_comap]
  exact ((hasBasis_nhds_mkWhiskerFiber_open ⊥ δ).comap _).congr (fun _ ↦ Iff.rfl)
    fun U _ ↦ preimage_equiv_whiskerFiberSet_bot δ U
/-- Every set open in `qtopTopology X x₀` is open in `whiskerGroupTopology X x₀`. -/
theorem isOpen_whiskerGroup_of_isOpen_qtop {x₀ : X} {V : Set (FundamentalGroup X x₀)}
    (hV : IsOpen[qtopTopology X x₀] V) : IsOpen[whiskerGroupTopology X x₀] V := by
  suffices hopen : IsOpen (ofWhiskerGroup (x₀ := x₀) ⁻¹' V) by
    let _ := whiskerGroupTopology X x₀
    convert isOpen_induced hopen using 1; ext g; simp [ofWhiskerGroup]
  rw [isOpen_iff_mem_nhds]; intro g hg
  obtain ⟨γ₀, hγ₀⟩ := surjective_loopToFundamentalGroup x₀ (ofWhiskerGroup g)
  obtain ⟨W, hW_open, hW_pre⟩ := isOpen_induced_iff.mp
    (by exact hV : IsOpen (loopToFundamentalGroup ⁻¹' V))
  have hmem₀ : γ₀ ∈ ContinuousMap.ofClass ⁻¹' W := by
    rw [hW_pre, mem_preimage, hγ₀]; exact hg
  obtain ⟨O, hO_open, hγO, hdef⟩ :=
    exists_open_deform_nhds (BasedPath.ofPath γ₀) (hW_open.mem_nhds hmem₀)
  rw [BasedPath.endpoint_ofPath] at hγO
  refine (hasBasis_nhds_whiskerGroup_open g).mem_iff.mpr ⟨O, ⟨hO_open, hγO⟩, ?_⟩
  rintro k ⟨β, hβ, hk⟩; let δ := β.cast (BasedPath.endpoint_ofPath γ₀) rfl
  obtain ⟨η, hend, hηW, hhom⟩ := hdef x₀ δ fun _ ⟨s, hs⟩ ↦ hs ▸ hβ (mem_range_self s)
  let η₀ : Path x₀ x₀ := η.toPath.cast rfl hend.symm
  have hηV : loopToFundamentalGroup η₀ ∈ V := by
    have hmem : η₀ ∈ ContinuousMap.ofClass ⁻¹' W := hηW; rwa [hW_pre] at hmem
  have h2 : (BasedPath.ofPath γ₀).toPath.trans δ = γ₀.trans β := by
    ext s; simp only [Path.trans_apply]; split_ifs <;> rfl
  change ofWhiskerGroup k ∈ V
  rwa [hk, ← hγ₀, ← loopToFundamentalGroup_trans,
    ← loopToFundamentalGroup_eq_of_homotopic (h2 ▸ hhom)]
variable (X) in
/-- The whisker topology on `FundamentalGroup X x₀` is finer (`≤`) than `qtopTopology X x₀`. -/
theorem whiskerGroupTopology_le_qtopTopology (x₀ : X) :
    whiskerGroupTopology X x₀ ≤ qtopTopology X x₀ :=
  fun _ hV ↦ isOpen_whiskerGroup_of_isOpen_qtop hV
/-- Transport a subgroup of `FundamentalGroup X x₀` to `WhiskerFundamentalGroup X x₀`. -/
@[expose] def toWhiskerSubgroup {x₀ : X} (H : Subgroup (FundamentalGroup X x₀)) :
    Subgroup (WhiskerFundamentalGroup X x₀) := H.map toWhiskerGroup.toMonoidHom
@[simp] theorem mem_toWhiskerSubgroup_iff {x₀ : X} (H : Subgroup (FundamentalGroup X x₀))
    (g : WhiskerFundamentalGroup X x₀) :
    g ∈ toWhiskerSubgroup H ↔ ofWhiskerGroup g ∈ H := by
  change g ∈ H.map toWhiskerGroup.toMonoidHom ↔ ofWhiskerGroup g ∈ H
  rw [Subgroup.mem_map_equiv]; rfl
instance instNormalToWhiskerSubgroup {x₀ : X} (H : Subgroup (FundamentalGroup X x₀)) [H.Normal] :
    (toWhiskerSubgroup H).Normal :=
  ⟨fun x hx g ↦ by
    rw [mem_toWhiskerSubgroup_iff] at hx ⊢
    rw [map_mul, map_mul, map_inv]
    exact ‹H.Normal›.conj_mem _ hx (ofWhiskerGroup g)⟩
/-- Canonical homeomorphism `π₁^wh(X, x₀) / H ≃ₜ (p_H⁻¹(x₀))^wh` for any subgroup `H`. -/
def whiskerQuotientHomeomorphFiber (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) :
    (WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H) ≃ₜ WhiskerFiber x₀ H x₀ := by
  let c : (WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H) ≃ (FundamentalGroup X x₀ ⧸ H) :=
    Quotient.congr ofWhiskerGroup.toEquiv fun a b ↦ by
      simp only [QuotientGroup.leftRel_apply, toWhiskerSubgroup, Subgroup.mem_map]
      exact ⟨fun ⟨x, hx, h⟩ ↦ by cases a; cases b; cases h; exact hx, fun h ↦ ⟨_, h, rfl⟩⟩
  let e := c.trans (quotientEquivWhiskerFiber x₀ H)
  let π : WhiskerFundamentalGroup X x₀ → (WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H) :=
    QuotientGroup.mk
  have hπ : IsQuotientMap π := QuotientGroup.isQuotientMap_mk _
  have hcomp : ∀ γ : Path x₀ x₀, e (π (toWhiskerGroup (loopToFundamentalGroup γ))) =
      mkWhiskerFiber H γ := fun _ ↦ rfl
  have hrep : ∀ g : WhiskerFundamentalGroup X x₀,
      ∃ α : Path x₀ x₀, g = toWhiskerGroup (loopToFundamentalGroup α) := fun g ↦
    let ⟨α, hα⟩ := surjective_loopToFundamentalGroup x₀ (ofWhiskerGroup g)
    ⟨α, ofWhiskerGroup.injective hα.symm⟩
  have hcont : Continuous e := by
    rw [hπ.continuous_iff, continuous_iff_continuousAt]
    intro g; obtain ⟨α, rfl⟩ := hrep g; rw [ContinuousAt, Function.comp_apply, hcomp]
    refine ((hasBasis_nhds_mkWhiskerFiber_open H α).tendsto_right_iff).mpr fun U ⟨hU, hx₀U⟩ ↦
      (hasBasis_nhds_whiskerGroup_open _).mem_iff.mpr ⟨U, ⟨hU, hx₀U⟩, ?_⟩
    rintro k ⟨β, hβ, hk⟩
    obtain rfl : k = toWhiskerGroup (loopToFundamentalGroup (α.trans β)) :=
      ofWhiskerGroup.injective (by simpa [ofWhiskerGroup] using hk)
    change e (π _) ∈ whiskerFiberSet H α U; rw [hcomp]; exact ⟨β, hβ, rfl⟩
  have hopen : IsOpenMap e := by
    intro O hO
    have heq_img : e '' O = (e ∘ π) '' (π ⁻¹' O) := by
      rw [image_comp, hπ.surjective.image_preimage]
    rw [heq_img, isOpen_iff_mem_nhds]; rintro _ ⟨g, hg, rfl⟩; obtain ⟨α, rfl⟩ := hrep g
    obtain ⟨U, ⟨hU, hx₀U⟩, hUO⟩ :=
      (hasBasis_nhds_whiskerGroup_open _).mem_iff.mp ((hO.preimage hπ.continuous).mem_nhds hg)
    rw [Function.comp_apply, hcomp]
    refine Filter.mem_of_superset ((isOpen_whiskerFiberSet α hU hx₀U).mem_nhds ⟨Path.refl x₀,
      by rintro _ ⟨_, rfl⟩; exact hx₀U,
      Subtype.ext (mkWhiskerPath_eq_of_homotopic H (Path.Homotopic.trans_refl α)).symm⟩) ?_
    rintro _ ⟨β, hβ, rfl⟩
    exact ⟨toWhiskerGroup (loopToFundamentalGroup (α.trans β)),
      hUO ⟨β, hβ, by simp [ofWhiskerGroup]⟩, hcomp (α.trans β)⟩
  exact e.toHomeomorphOfContinuousOpen hcont hopen
@[simp] theorem whiskerQuotientHomeomorphFiber_mk {x₀ : X} (H : Subgroup (FundamentalGroup X x₀))
    (γ : Path x₀ x₀) :
    whiskerQuotientHomeomorphFiber x₀ H (QuotientGroup.mk (toWhiskerGroup
      (loopToFundamentalGroup γ))) = mkWhiskerFiber H γ := by rfl
instance instMulWhiskerFiber (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) [H.Normal] :
    Mul (WhiskerFiber x₀ H x₀) :=
  ⟨fun q₁ q₂ ↦ quotientEquivWhiskerFiber x₀ H
    ((quotientEquivWhiskerFiber x₀ H).symm q₁ * (quotientEquivWhiskerFiber x₀ H).symm q₂)⟩
instance instOneWhiskerFiber (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) [H.Normal] :
    One (WhiskerFiber x₀ H x₀) := ⟨quotientEquivWhiskerFiber x₀ H 1⟩
instance instInvWhiskerFiber (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) [H.Normal] :
    Inv (WhiskerFiber x₀ H x₀) :=
  ⟨fun q ↦ quotientEquivWhiskerFiber x₀ H ((quotientEquivWhiskerFiber x₀ H).symm q)⁻¹⟩
instance instGroupWhiskerFiber (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) [H.Normal] :
    Group (WhiskerFiber x₀ H x₀) :=
  let e := quotientEquivWhiskerFiber x₀ H
  { instMulWhiskerFiber x₀ H, instOneWhiskerFiber x₀ H, instInvWhiskerFiber x₀ H with
    mul_assoc := fun a b c ↦ by
      change e (e.symm (e _) * _) = e (_ * e.symm (e _)); simp [e, mul_assoc]
    one_mul := fun a ↦ by change e (e.symm (e 1) * _) = a; simp [e]
    mul_one := fun a ↦ by change e (_ * e.symm (e 1)) = a; simp [e]
    inv_mul_cancel := fun a ↦ by change e (e.symm (e _) * _) = e 1; simp [e] }
/-- Path-concatenation operation `([α]_H, [β]_H) ↦ [α * β]_H` on `WhiskerFiber x₀ H x₀`. -/
@[expose] def fiberConcat {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)} [H.Normal]
    (q₁ q₂ : WhiskerFiber x₀ H x₀) : WhiskerFiber x₀ H x₀ := q₂ * q₁
theorem fiberConcat_def {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)} [H.Normal]
    (q₁ q₂ : WhiskerFiber x₀ H x₀) : fiberConcat q₁ q₂ = q₂ * q₁ := by rfl
theorem mul_whiskerFiber_eq_fiberConcat {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)} [H.Normal]
    (q₁ q₂ : WhiskerFiber x₀ H x₀) : q₁ * q₂ = fiberConcat q₂ q₁ := by rfl
@[simp] theorem fiberConcat_mkWhiskerFiber {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    [H.Normal] (α β : Path x₀ x₀) :
    fiberConcat (mkWhiskerFiber H α) (mkWhiskerFiber H β) = mkWhiskerFiber H (α.trans β) := by
  change quotientEquivWhiskerFiber x₀ H
    ((quotientEquivWhiskerFiber x₀ H).symm (mkWhiskerFiber H β) *
      (quotientEquivWhiskerFiber x₀ H).symm (mkWhiskerFiber H α)) = _
  rw [← quotientEquivWhiskerFiber_mk H α, ← quotientEquivWhiskerFiber_mk H β,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← QuotientGroup.mk_mul,
    ← loopToFundamentalGroup_trans, quotientEquivWhiskerFiber_mk]
@[simp] theorem inv_mkWhiskerFiber {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)} [H.Normal]
    (α : Path x₀ x₀) : (mkWhiskerFiber H α)⁻¹ = mkWhiskerFiber H α.symm := by
  change quotientEquivWhiskerFiber x₀ H
    ((quotientEquivWhiskerFiber x₀ H).symm (mkWhiskerFiber H α))⁻¹ = _
  rw [← quotientEquivWhiskerFiber_mk H α, Equiv.symm_apply_apply, ← QuotientGroup.mk_inv,
    ← loopToFundamentalGroup_symm, quotientEquivWhiskerFiber_mk]
theorem whiskerFundamentalGroupHomeomorphFiberBot_one (x₀ : X) :
    whiskerFundamentalGroupHomeomorphFiberBot x₀ 1 = 1 := by rfl
theorem whiskerFundamentalGroupHomeomorphFiberBot_mul {x₀ : X}
    (g₁ g₂ : WhiskerFundamentalGroup X x₀) :
    whiskerFundamentalGroupHomeomorphFiberBot x₀ (g₁ * g₂) =
      whiskerFundamentalGroupHomeomorphFiberBot x₀ g₁ *
        whiskerFundamentalGroupHomeomorphFiberBot x₀ g₂ := by
  obtain ⟨α, hα⟩ := surjective_loopToFundamentalGroup x₀ (ofWhiskerGroup g₁)
  obtain ⟨β, hβ⟩ := surjective_loopToFundamentalGroup x₀ (ofWhiskerGroup g₂)
  obtain rfl : g₁ = toWhiskerGroup (loopToFundamentalGroup α) := ofWhiskerGroup.injective hα.symm
  obtain rfl : g₂ = toWhiskerGroup (loopToFundamentalGroup β) := ofWhiskerGroup.injective hβ.symm
  rw [← map_mul, ← loopToFundamentalGroup_trans, whiskerFundamentalGroupHomeomorphFiberBot_loop,
    whiskerFundamentalGroupHomeomorphFiberBot_loop, whiskerFundamentalGroupHomeomorphFiberBot_loop,
    mul_whiskerFiber_eq_fiberConcat, fiberConcat_mkWhiskerFiber]
theorem whiskerFundamentalGroupHomeomorphFiberBot_inv {x₀ : X} (g : WhiskerFundamentalGroup X x₀) :
    whiskerFundamentalGroupHomeomorphFiberBot x₀ g⁻¹ =
      (whiskerFundamentalGroupHomeomorphFiberBot x₀ g)⁻¹ := by
  obtain ⟨α, hα⟩ := surjective_loopToFundamentalGroup x₀ (ofWhiskerGroup g)
  obtain rfl : g = toWhiskerGroup (loopToFundamentalGroup α) := ofWhiskerGroup.injective hα.symm
  rw [← map_inv, ← loopToFundamentalGroup_symm, whiskerFundamentalGroupHomeomorphFiberBot_loop,
    whiskerFundamentalGroupHomeomorphFiberBot_loop, inv_mkWhiskerFiber]
theorem whiskerQuotientHomeomorphFiber_one (x₀ : X) (H : Subgroup (FundamentalGroup X x₀))
    [H.Normal] : whiskerQuotientHomeomorphFiber x₀ H 1 = 1 := by rfl
theorem whiskerQuotientHomeomorphFiber_mul {x₀ : X} (H : Subgroup (FundamentalGroup X x₀))
    [H.Normal] (c₁ c₂ : WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H) :
    whiskerQuotientHomeomorphFiber x₀ H (c₁ * c₂) =
      whiskerQuotientHomeomorphFiber x₀ H c₁ * whiskerQuotientHomeomorphFiber x₀ H c₂ := by
  induction c₁ using Quotient.inductionOn' with | h g₁ =>
  induction c₂ using Quotient.inductionOn' with | h g₂ =>
  obtain ⟨α, hα⟩ := surjective_loopToFundamentalGroup x₀ (ofWhiskerGroup g₁)
  obtain ⟨β, hβ⟩ := surjective_loopToFundamentalGroup x₀ (ofWhiskerGroup g₂)
  obtain rfl : g₁ = toWhiskerGroup (loopToFundamentalGroup α) := ofWhiskerGroup.injective hα.symm
  obtain rfl : g₂ = toWhiskerGroup (loopToFundamentalGroup β) := ofWhiskerGroup.injective hβ.symm
  change whiskerQuotientHomeomorphFiber x₀ H (QuotientGroup.mk (_ * _)) =
    whiskerQuotientHomeomorphFiber x₀ H (QuotientGroup.mk _) *
      whiskerQuotientHomeomorphFiber x₀ H (QuotientGroup.mk _)
  rw [← map_mul, ← loopToFundamentalGroup_trans, whiskerQuotientHomeomorphFiber_mk,
    whiskerQuotientHomeomorphFiber_mk, whiskerQuotientHomeomorphFiber_mk,
    mul_whiskerFiber_eq_fiberConcat, fiberConcat_mkWhiskerFiber]
theorem whiskerQuotientHomeomorphFiber_inv {x₀ : X} (H : Subgroup (FundamentalGroup X x₀))
    [H.Normal] (c : WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H) :
    whiskerQuotientHomeomorphFiber x₀ H c⁻¹ =
      (whiskerQuotientHomeomorphFiber x₀ H c)⁻¹ := by
  induction c using Quotient.inductionOn' with | h g =>
  obtain ⟨α, hα⟩ := surjective_loopToFundamentalGroup x₀ (ofWhiskerGroup g)
  obtain rfl : g = toWhiskerGroup (loopToFundamentalGroup α) := ofWhiskerGroup.injective hα.symm
  change whiskerQuotientHomeomorphFiber x₀ H (QuotientGroup.mk _⁻¹) =
    (whiskerQuotientHomeomorphFiber x₀ H (QuotientGroup.mk _))⁻¹
  rw [← map_inv, ← loopToFundamentalGroup_symm, whiskerQuotientHomeomorphFiber_mk,
    whiskerQuotientHomeomorphFiber_mk, inv_mkWhiskerFiber]
/-- Path concatenation `([α]_H, [β]_H) ↦ [α * β]_H` is well-defined on `WhiskerFiber x₀ H x₀` if
and only if `H` is a normal subgroup of `FundamentalGroup X x₀`. -/
theorem wellDefined_fiberConcat_iff_normal {x₀ : X} (H : Subgroup (FundamentalGroup X x₀)) :
    (∀ α₁ α₂ β₁ β₂ : Path x₀ x₀,
      mkWhiskerFiber H α₁ = mkWhiskerFiber H α₂ → mkWhiskerFiber H β₁ = mkWhiskerFiber H β₂ →
      mkWhiskerFiber H (α₁.trans β₁) = mkWhiskerFiber H (α₂.trans β₂)) ↔ H.Normal := by
  refine ⟨fun hwd ↦ ⟨fun h hh g ↦ ?_⟩, fun _ _ _ _ _ hα hβ ↦ ?_⟩
  · obtain ⟨η, rfl⟩ := surjective_loopToFundamentalGroup x₀ h
    obtain ⟨γ, rfl⟩ := surjective_loopToFundamentalGroup x₀ g
    have hη : mkWhiskerFiber H η = mkWhiskerFiber H (Path.refl x₀) := by
      rw [mkWhiskerFiber_eq_iff, loopOfPair_loops, loopToFundamentalGroup_refl, inv_one, one_mul]
      exact hh
    have htr := hwd γ.symm γ.symm η (Path.refl x₀) rfl hη
    have h_refl : mkWhiskerFiber H (γ.symm.trans (Path.refl x₀)) = mkWhiskerFiber H γ.symm :=
      Subtype.ext (mkWhiskerPath_eq_of_homotopic H (Path.Homotopic.trans_refl γ.symm))
    rw [h_refl, mkWhiskerFiber_eq_iff, loopOfPair_loops, loopToFundamentalGroup_trans,
      loopToFundamentalGroup_symm, inv_inv, ← mul_assoc] at htr
    exact htr
  · rw [← fiberConcat_mkWhiskerFiber, ← fiberConcat_mkWhiskerFiber, hα, hβ]
end FibersAndGroups

end Papers.arxiv_1704_07408
