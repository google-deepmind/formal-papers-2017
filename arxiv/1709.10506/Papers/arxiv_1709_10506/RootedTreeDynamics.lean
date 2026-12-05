module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel R. Figueiredo, Giulio Iacobelli,
   Roberto I. Oliveira, Bruce Reed, Rodrigo Ribeiro, "Building your path to escape from home",
   arXiv:1709.10506, https://arxiv.org/abs/1709.10506. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1709_10506.AppendixLocalWeak
public import Papers.arxiv_1709_10506.RootedTrees
public import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Tightness, Local Weak Convergence, and Quotient BGRW Dynamics on Rooted Trees

Formalizes (under standard Lean axioms) compactness of bounded-ball-degree intersections,
tightness and countable bounded-local weak convergence criteria on `RootedTreeClass` (`𝒯_*`),
the quotient Bernoulli Growth Random Walk (BGRW) Markov transition kernel `K_p` (`treeBGRWKernel`)
and bounded-Lipschitz preservation, the trajectory law `treeBGRWLaw`, empirical and Cesàro
probability measures (`empiricalMeasure`, `cesaroMeasure`) with expectation duality, the hitting
stopping time `tauPath` (`τ_ℓ`), and `p`-escapability (`IsPEscapable`).

## Source correspondence

* `finiteinfinite.tex` (`arXiv:1709.10506`, §6.1, lines 31–85):
  `empiricalMeasure` (Definition 6.1), `tauPath` (`τ_ℓ`), `IsPEscapable` (Definition 6.3).
* `localweak.tex` (§7, lines 5–25, 48, 88–91, 112–115) &
  `appendix_localweak.tex` (§B.2, lines 58–73):
  `\label{prop:convergencelocal}` (Proposition 7.1), `\label{fact:bl}` (Fact 7.1), `cesaroMeasure`.
-/

public section

namespace Papers.arxiv_1709_10506

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph TopologicalSpace
open scoped ENNReal NNReal Topology

private lemma exists_exp_neg_lt' {c : ℝ} (hc : 0 < c) : ∃ r : ℕ, Real.exp (-(r : ℝ)) < c := by
  obtain ⟨r, hr⟩ := exists_nat_gt c⁻¹; refine ⟨r, ?_⟩; rw [Real.exp_neg]
  simpa [inv_inv] using (inv_lt_inv₀ (Real.exp_pos _) (inv_pos.mpr hc)).mpr
    (hr.trans (by linarith [Real.add_one_le_exp (r : ℝ)]))
private lemma tree_path_len' {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : p.length = G.dist u v := by
  obtain ⟨q, hq, hlen⟩ := (hT.connected u v).exists_path_of_dist
  rw [(hT.existsUnique_path u v).unique hp hq, hlen]
private lemma ncard_nb_eq_iso' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : (G.neighborSet v).ncard = (H.neighborSet (e v)).ncard := by
  have heq : e '' G.neighborSet v = H.neighborSet (e v) := by
    ext w; simp only [mem_image, mem_neighborSet]
    exact ⟨fun ⟨_, hu, he⟩ ↦ he ▸ e.map_adj_iff.mpr hu,
      fun hw ↦ ⟨e.symm w, by rwa [← e.map_adj_iff, e.apply_symm_apply], e.apply_symm_apply w⟩⟩
  rw [← heq, Set.ncard_image_of_injective _ e.injective]

/-! ### 1. Tightness and Countable Local Weak Convergence (`Proposition 7.1` / `§B.2`) -/

private def ballCardBound (kSeq : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1 | r + 1 => ballCardBound kSeq r * (kSeq r + 1)
private lemma ncard_closedBall_le {V : Type*} {G : SimpleGraph V} (hlf : G.IsLocallyFinite)
    (o : V) (kSeq : ℕ → ℕ) (hd : ∀ r, ∀ v ∈ G.closedBallSet o r, (G.neighborSet v).ncard ≤ kSeq r) :
    ∀ r, (G.closedBallSet o r).ncard ≤ ballCardBound kSeq r
  | 0 => by simp [ballCardBound]
  | r + 1 => by
    classical
    have hfr := hlf.finite_closedBallSet o r; have hfrs := hlf.finite_closedBallSet o (r + 1)
    have hsub : hfrs.toFinset ⊆ hfr.toFinset.biUnion fun v ↦ insert v (hlf v).toFinset := by
      intro w hw; rw [Set.Finite.mem_toFinset, closedBallSet_succ_eq_biUnion] at hw
      rcases Set.mem_iUnion₂.mp hw with ⟨v, hv, hwv⟩
      refine Finset.mem_biUnion.mpr ⟨v, hfr.mem_toFinset.mpr hv, ?_⟩
      rcases Set.mem_insert_iff.mp hwv with rfl | hadj
      exacts [Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ((hlf v).mem_toFinset.mpr hadj)]
    calc (G.closedBallSet o (r + 1)).ncard = hfrs.toFinset.card := Set.ncard_eq_toFinset_card _ hfrs
      _ ≤ (hfr.toFinset.biUnion fun v ↦ insert v (hlf v).toFinset).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ hfr.toFinset, (insert v (hlf v).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ hfr.toFinset, (kSeq r + 1) := Finset.sum_le_sum fun v hv ↦
          (Finset.card_insert_le v _).trans (Nat.add_le_add_right
            (Set.ncard_eq_toFinset_card _ (hlf v) ▸ hd r v (hfr.mem_toFinset.mp hv)) 1)
      _ = (G.closedBallSet o r).ncard * (kSeq r + 1) := by simp [Set.ncard_eq_toFinset_card _ hfr]
      _ ≤ _ := Nat.mul_le_mul_right _ (ncard_closedBall_le hlf o kSeq hd r)
/-- Compactness of diagonal bounded-ball-degree intersections in `RootedTreeClass`. -/
theorem isCompact_iInter_maxBallDeg_le (kSeq : ℕ → ℕ) :
    IsCompact (⋂ r : ℕ, {x : RootedTreeClass | maxBallDeg r x ≤ kSeq r}) := by
  let K := ⋂ r : ℕ, {x : RootedTreeClass | maxBallDeg r x ≤ kSeq r}
  have hcl : IsClosed K := isClosed_iInter fun r ↦ by
    rw [show {x : RootedTreeClass | maxBallDeg r x ≤ kSeq r} =
        {x : RootedTreeClass | (maxBallDeg r x : ℝ) ≤ (kSeq r : ℝ)} by ext; simp [Nat.cast_le]]
    exact isClosed_le (isRLocal_maxBallDeg r).continuous continuous_const
  refine isCompact_iff_totallyBounded_isComplete.mpr
    ⟨Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_, hcl.isComplete⟩
  obtain ⟨r, hexp⟩ := exists_exp_neg_lt' hε
  have hSf : (treeBall r '' K).Finite := by
    refine ((finite_rootedCountableClass_card_le (ballCardBound kSeq r)).subset ?_).of_finite_image
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
    rintro c ⟨_, ⟨x, hxK, rfl⟩, rfl⟩; obtain ⟨y, hy⟩ := RootedCountableClass.exists_rep x.1.1
    have hlf : y.IsLocallyFinite := by
      have hx_lf := x.1.2; rwa [← hy, RootedCountableClass.isLocallyFinite_mk] at hx_lf
    refine ⟨y.closedBall r, by
      change _ = (treeBall r x).1.1; rw [treeBall_val, ← hy, RootedCountableClass.ballClass_mk],
      ?_, (Set.ncard_congr' (y.closedBallPointedIso r).toIso.toEquiv) ▸ ncard_closedBall_le hlf
        y.root kSeq (fun j ↦ (maxBallDeg_le_iff_rep hy).mp (mem_iInter.mp hxK j)) r⟩
    let _ := (hlf.finite_closedBallSet y.root r).to_subtype
    let _ := Finite.of_equiv _ (y.closedBallPointedIso r).toIso.toEquiv.symm; exact Set.toFinite _
  exact ⟨treeBall r '' K, hSf, fun x hx ↦ mem_biUnion ⟨x, hx, rfl⟩
    (Metric.mem_ball.mpr ((dist_treeBall_le r x).trans_lt hexp))⟩
/-- One-indexed variant of `isCompact_iInter_maxBallDeg_le`. -/
theorem isCompact_biInter_one_le_maxBallDeg_le (kSeq : ℕ → ℕ) :
    IsCompact (⋂ r : ℕ, ⋂ (_ : 1 ≤ r), {x : RootedTreeClass | maxBallDeg r x ≤ kSeq r}) := by
  let k' : ℕ → ℕ := fun r ↦ if r = 0 then kSeq 1 else kSeq r
  rw [show (⋂ r : ℕ, ⋂ (_ : 1 ≤ r), {x : RootedTreeClass | maxBallDeg r x ≤ kSeq r}) =
      ⋂ r : ℕ, {x : RootedTreeClass | maxBallDeg r x ≤ k' r} by
    ext x; simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun h r ↦ ?_, fun h r hr ↦ by simpa [k', show r ≠ 0 by omega] using h r⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simpa [k'] using (maxBallDeg_mono (by omega : 0 ≤ 1) x).trans (h 1 le_rfl)
    · simpa [k', show r ≠ 0 by omega] using h r hr]
  exact isCompact_iInter_maxBallDeg_le k'
/-- One-indexed degree-tail tightness criterion on `RootedTreeClass`: if
`lim_{k → ∞} limsup_{n → ∞} Q_n({D_r ≥ k}) = 0` for every `r ≥ 1`, then `{Q_n}` is tight. -/
theorem isTightMeasureSet_of_one_le_maxBallDeg_limsup_zero
    (Q : ℕ → ProbabilityMeasure RootedTreeClass) (hlim : ∀ r : ℕ, 1 ≤ r → Tendsto (fun k : ℕ ↦
      limsup (fun n : ℕ ↦ (Q n : Measure RootedTreeClass).real {x | k ≤ maxBallDeg r x}) atTop)
      atTop (𝓝 0)) :
    IsTightMeasureSet (Set.range (fun n : ℕ ↦ (Q n : Measure RootedTreeClass))) := by
  let F : ℕ → ℕ → Set RootedTreeClass := fun r k ↦ {x | maxBallDeg r x ≤ k}
  refine isTightMeasureSet_of_doubleIndex_compl_limsup (F := F) (P := Q)
    (fun r _ k ↦ by
      rw [show F r k = {x | (maxBallDeg r x : ℝ) ≤ (k : ℝ)} by ext; simp [F, Nat.cast_le]]
      exact isClosed_le (isRLocal_maxBallDeg r).continuous continuous_const)
    (fun _ _ _ _ hab _ hx ↦ hx.trans hab)
    (fun r _ ↦ eq_univ_iff_forall.mpr fun x ↦
      mem_iUnion.mpr ⟨maxBallDeg r x, show maxBallDeg r x ≤ maxBallDeg r x from le_rfl⟩)
    isCompact_biInter_one_le_maxBallDeg_le fun r hr ↦ ?_
  have hshift : (fun k : ℕ ↦ limsup (fun n ↦ (Q n : Measure _).real (F r k)ᶜ) atTop) =
      fun k : ℕ ↦ limsup (fun n ↦ (Q n : Measure _).real {x | k + 1 ≤ maxBallDeg r x}) atTop :=
    funext fun k ↦ by
      congr 1; ext n; congr 1; ext x; simp only [F, mem_compl_iff, mem_ofPred_eq]; omega
  rw [hshift]; exact (hlim r hr).comp (tendsto_add_atTop_nat 1)
/-- Degree-tail tightness criterion on `RootedTreeClass`: if
`lim_{k → ∞} limsup_{n → ∞} Q_n({D_r ≥ k}) = 0` for all `r : ℕ`, then `{Q_n}` is tight. -/
theorem isTightMeasureSet_of_maxBallDeg_limsup_zero (Q : ℕ → ProbabilityMeasure RootedTreeClass)
    (hlim : ∀ r : ℕ, Tendsto (fun k : ℕ ↦
      limsup (fun n : ℕ ↦ (Q n : Measure RootedTreeClass).real {x | k ≤ maxBallDeg r x}) atTop)
      atTop (𝓝 0)) :
    IsTightMeasureSet (Set.range (fun n : ℕ ↦ (Q n : Measure RootedTreeClass))) :=
  isTightMeasureSet_of_one_le_maxBallDeg_limsup_zero Q fun r _ ↦ hlim r
/-- Countable `1`-bounded local separating and convergence-determining family `𝒮` on
`RootedTreeClass` for tight sequences of probability measures. -/
theorem exists_countable_bounded_local_convergence_criterion :
    ∃ 𝒮 : Set (RootedTreeClass → ℝ), 𝒮.Countable ∧
      (∀ g ∈ 𝒮, (∀ x : RootedTreeClass, |g x| ≤ 1) ∧ IsLocalFunction g) ∧
      (∀ P₁ P₂ : ProbabilityMeasure RootedTreeClass,
        (∀ g ∈ 𝒮, ∫ x, g x ∂(P₁ : Measure RootedTreeClass) =
          ∫ x, g x ∂(P₂ : Measure RootedTreeClass)) → P₁ = P₂) ∧
      (∀ Q : ℕ → ProbabilityMeasure RootedTreeClass,
        IsTightMeasureSet (Set.range (fun n : ℕ ↦ (Q n : Measure RootedTreeClass))) →
        ((∀ g ∈ 𝒮, ∃ c : ℝ,
            Tendsto (fun n : ℕ ↦ ∫ x, g x ∂(Q n : Measure RootedTreeClass)) atTop (𝓝 c)) →
          ∃! P : ProbabilityMeasure RootedTreeClass, Tendsto Q atTop (𝓝 P)) ∧
        (∀ P : ProbabilityMeasure RootedTreeClass, Tendsto Q atTop (𝓝 P) ↔
          ∀ g ∈ 𝒮, Tendsto (fun n : ℕ ↦ ∫ x, g x ∂(Q n : Measure RootedTreeClass))
            atTop (𝓝 (∫ x, g x ∂(P : Measure RootedTreeClass))))) := by
  obtain ⟨𝒜, h𝒜c, h𝒜l, h𝒜s, h𝒜v⟩ := exists_universal_countable_boundedLipschitz RootedTreeClass
  let 𝒮 : Set (RootedTreeClass → ℝ) := {g | ∃ f ∈ 𝒜, ∃ m : ℕ, g = f ∘ treeBall m}
  have h𝒮c : 𝒮.Countable := by
    have heq : 𝒮 = (fun p : (↥𝒜 × ℕ) ↦ p.1.1 ∘ treeBall p.2) '' Set.univ := by
      ext g
      simp only [𝒮, mem_ofPred_eq, mem_image, mem_univ, true_and, Prod.exists, Subtype.exists]
      exact ⟨fun ⟨f, hf, m, h⟩ ↦ ⟨f, hf, m, h.symm⟩, fun ⟨f, hf, m, h⟩ ↦ ⟨f, hf, m, h.symm⟩⟩
    rw [heq]; let _ := h𝒜c.to_subtype; exact Set.countable_univ.image _
  have happrox : ∀ {f} (hf : f ∈ 𝒜) (μ : ProbabilityMeasure RootedTreeClass) (m : ℕ),
      |∫ x, f x ∂(μ : Measure _) - ∫ x, (f ∘ treeBall m) x ∂(μ : Measure _)| ≤
        Real.exp (-(m : ℝ)) := fun {f} hf μ m ↦ by
    have hfm : Integrable f (μ : Measure _) := Integrable.of_bound
      (h𝒜l f hf).2.continuous.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using (h𝒜l f hf).1 x)
    have hgm : Integrable (f ∘ treeBall m) (μ : Measure _) := Integrable.of_bound
      ((h𝒜l f hf).2.continuous.comp (lipschitzWith_one_treeBall m).continuous).aestronglyMeasurable
      1 (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using (h𝒜l f hf).1 _)
    have hpt : ∀ x, ‖f x - (f ∘ treeBall m) x‖ ≤ Real.exp (-(m : ℝ)) := fun x ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact ((h𝒜l f hf).2.dist_le_mul x (treeBall m x)).trans (by simpa using dist_treeBall_le m x)
    rw [← integral_sub hfm hgm, ← Real.norm_eq_abs]
    simpa [probReal_univ] using norm_integral_le_of_norm_le_const (ae_of_all (μ : Measure _) hpt)
  have htri3 : ∀ {a a' b' b c d : ℝ}, |a - a'| ≤ c → |b - b'| ≤ c → |a' - b'| < d →
      |a - b| < 2 * c + d := fun {a a' b' b _ _} h1 h2 h3 ↦ by
    have h_a := abs_sub_le a a' b; have h_b := abs_sub_le a' b' b; rw [abs_sub_comm] at h2; linarith
  refine ⟨𝒮, h𝒮c, fun g ⟨f, hf, m, hg⟩ ↦ hg ▸ ⟨fun _ ↦ (h𝒜l f hf).1 _,
      ⟨m, fun x ↦ congrArg f (treeBall_idem m x)⟩⟩,
    fun P₁ P₂ hEq ↦ h𝒜s P₁ P₂ fun f hf ↦ eq_of_abs_sub_le_all fun ε hε ↦ by
      obtain ⟨m, hexp⟩ := exists_exp_neg_lt' (show 0 < ε / 2 by positivity)
      have h0 : |∫ x, (f ∘ treeBall m) x ∂(P₁ : Measure _) -
          ∫ x, (f ∘ treeBall m) x ∂(P₂ : Measure _)| < ε - 2 * Real.exp (-(m : ℝ)) := by
        rw [hEq (f ∘ treeBall m) ⟨f, hf, m, rfl⟩, sub_self, abs_zero]; linarith
      linarith [htri3 (happrox hf P₁ m) (happrox hf P₂ m) h0],
    fun Q hTight ↦ ⟨fun hconv ↦ (h𝒜v Q hTight).1 fun f hf ↦ cauchySeq_tendsto_of_complete
        (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_), fun P ↦ ⟨fun hQP g hg ↦ ?_, fun hS ↦ ?_⟩⟩⟩
  · obtain ⟨m, hexp⟩ := exists_exp_neg_lt' (show 0 < ε / 3 by positivity)
    obtain ⟨_, hc⟩ := hconv (f ∘ treeBall m) ⟨f, hf, m, rfl⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have hNij : |∫ x, (f ∘ treeBall m) x ∂(Q i : Measure _) -
        ∫ x, (f ∘ treeBall m) x ∂(Q j : Measure _)| < ε / 3 := by
      simpa [Real.dist_eq] using hN i hi j hj
    rw [Real.dist_eq]; linarith [htri3 (happrox hf (Q i) m) (happrox hf (Q j) m) hNij]
  · rcases hg with ⟨f, hf, m, rfl⟩
    let g' : BoundedContinuousFunction RootedTreeClass ℝ :=
      { toFun := f ∘ treeBall m
        continuous_toFun := (h𝒜l f hf).2.continuous.comp (lipschitzWith_one_treeBall m).continuous
        map_bounded' := ⟨2, fun x y ↦ by
          rw [Real.dist_eq]; dsimp only [Function.comp_apply]
          exact (abs_sub _ _).trans
            (by linarith [(h𝒜l f hf).1 (treeBall m x), (h𝒜l f hf).1 (treeBall m y)])⟩ }
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQP g'
  · refine ((h𝒜v Q hTight).2 P).mpr fun f hf ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨m, hexp⟩ := exists_exp_neg_lt' (show 0 < ε / 3 by positivity)
    obtain ⟨N, hN⟩ :=
      Metric.tendsto_atTop.mp (hS (f ∘ treeBall m) ⟨f, hf, m, rfl⟩) (ε / 3) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hNn : |∫ x, (f ∘ treeBall m) x ∂(Q n : Measure _) -
        ∫ x, (f ∘ treeBall m) x ∂(P : Measure _)| < ε / 3 := by simpa [Real.dist_eq] using hN n hn
    rw [Real.dist_eq]; linarith [htri3 (happrox hf (Q n) m) (happrox hf P m) hNn]

/-! ### 2. Quotient BGRW Kernel `K_p` and Bounded-Lipschitz Preservation (`Fact 7.1`) -/

/-- Simple graph obtained from `G` by attaching a fresh leaf `none` adjacent exclusively to
`some o`. -/
def attachLeaf {V : Type*} (G : SimpleGraph V) (o : V) : SimpleGraph (Option V) where
  Adj u v := match u, v with
    | some a, some b => G.Adj a b | some a, none => a = o
    | none, some b => b = o | none, none => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun u h ↦ by cases u with | none => exact h | some a => exact G.loopless.irrefl a h⟩
theorem attachLeaf_adj_none_none {V : Type*} (G : SimpleGraph V) (o : V) :
    ¬(attachLeaf G o).Adj none none := id
@[simp, grind =] theorem attachLeaf_adj_none_some {V : Type*} (G : SimpleGraph V) (o b : V) :
    (attachLeaf G o).Adj none (some b) ↔ b = o := Iff.rfl
@[simp, grind =] theorem attachLeaf_adj_some_none {V : Type*} (G : SimpleGraph V) (o a : V) :
    (attachLeaf G o).Adj (some a) none ↔ a = o := Iff.rfl
@[simp, grind =] theorem attachLeaf_adj_some_some {V : Type*} (G : SimpleGraph V) (o a b : V) :
    (attachLeaf G o).Adj (some a) (some b) ↔ G.Adj a b := Iff.rfl
/-- Attaching a fresh leaf to any vertex of a tree yields a tree. -/
theorem attachLeaf_isTree {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) (o : V) :
    (attachLeaf G o).IsTree := by
  classical
  have hsome : ∀ v, (attachLeaf G o).Reachable (some o) (some v) :=
    fun v ↦ (hT.connected o v).map ⟨some, fun h ↦ h⟩
  refine ⟨⟨fun a b ↦ by
    cases a <;> cases b
    exacts [.refl _, (Adj.reachable rfl).symm.trans (hsome _),
      (hsome _).symm.trans (Adj.reachable rfl), (hsome _).symm.trans (hsome _)]⟩,
    isAcyclic_of_forall_adj_le_eq (Option.elim · (1 : ℕ) (fun v ↦ G.dist o v)) ?_⟩
  rintro (_ | v) (_ | u) (_ | w) hvu hvw hle1 hle2
  · exact hvu.elim
  · exact hvu.elim
  · exact hvw.elim
  · exact congrArg some ((show u = o from hvu).trans (show w = o from hvw).symm)
  · rfl
  · cases hvu; have h0 : G.dist o w ≤ 0 := by simpa using hle2
    have h2 : G.dist o w = 1 :=
      Nat.cast_injective ((hT.connected o w).coe_dist_eq_edist.trans (edist_eq_one_iff_adj.mpr hvw))
    omega
  · cases hvw; have h0 : G.dist o u ≤ 0 := by simpa using hle1
    have h2 : G.dist o u = 1 :=
      Nat.cast_injective ((hT.connected o u).coe_dist_eq_edist.trans (edist_eq_one_iff_adj.mpr hvu))
    omega
  · simp only [Option.elim_some] at hle1 hle2
    obtain ⟨p, hp, _⟩ := (hT.connected o v).exists_path_of_dist
    have hpar : ∀ {z}, G.Adj v z → G.dist o z ≤ G.dist o v → z = p.penultimate :=
      fun {z} hadj hle ↦ by
        rcases hT.dist_eq_dist_add_one_of_adj o hadj with h1 | h2
        · obtain ⟨q, hq, _⟩ := (hT.connected o z).exists_path_of_dist
          have hvn : v ∉ q.support := fun hm ↦ by
            have h1' := tree_path_len' hT (hq.takeUntil hm)
            have h2' := q.length_takeUntil_le_length hm; omega
          exact hT.isAcyclic.eq_penultimate_of_adj_end hp hadj
            (hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq hadj hvn)
        · omega
    exact congrArg some ((hpar hvu hle1).trans (hpar hvw hle2).symm)
/-- Attaching a fresh leaf preserves local finiteness. -/
theorem attachLeaf_isLocallyFinite {V : Type*} {G : SimpleGraph V} (hlf : G.IsLocallyFinite)
    (o : V) : (attachLeaf G o).IsLocallyFinite := by
  rintro (_ | v)
  · exact (Set.finite_singleton (some o)).subset fun w hw ↦ by
      cases w with | none => exact hw.elim | some _ => exact congrArg some hw
  · exact ((hlf v).image some |>.insert none).subset fun w hw ↦ by
      cases w with
      | none => exact mem_insert none _
      | some b => exact mem_insert_of_mem _ ⟨b, hw, rfl⟩
private def attachLeafIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {o₁ : V} {o₂ : W} (e : PointedIso G o₁ H o₂) :
    PointedIso (attachLeaf G o₁) (some o₁) (attachLeaf H o₂) (some o₂) where
  toIso :=
    { toEquiv := Equiv.optionCongr e.toIso.toEquiv
      map_rel_iff' := by
        rintro (_ | a) (_ | b)
        exacts [Iff.rfl,
          ⟨fun h ↦ e.toIso.injective (h.trans e.map_root.symm), fun h ↦ h ▸ e.map_root⟩,
          ⟨fun h ↦ e.toIso.injective (h.trans e.map_root.symm), fun h ↦ h ▸ e.map_root⟩,
          e.map_adj_iff] }
  map_root' := congrArg some e.map_root
private lemma attachLeaf_edist_some {V : Type*} {G : SimpleGraph V} (o v : V) :
    (attachLeaf G o).edist (some o) (some v) = G.edist o v := by
  refine le_antisymm (SimpleGraph.Hom.edist_le (⟨some, fun h ↦ h⟩ : G →g attachLeaf G o) o v) ?_
  rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]; refine le_sInf fun d ⟨w, hw⟩ ↦ ?_
  suffices ∀ {a b : Option V} (p : (attachLeaf G o).Walk a b),
      G.edist (a.getD o) (b.getD o) ≤ p.length from (this w).trans_eq hw
  intro a b p; induction p with
  | nil => simp
  | @cons a' b' c' hadj q ih =>
    have hstep : G.edist (a'.getD o) (b'.getD o) ≤ 1 := by
      cases a' <;> cases b'
      exacts [hadj.elim, by simp [show _ = o from hadj], by simp [show _ = o from hadj],
        (G.edist_eq_one_iff_adj.mpr hadj).le]
    exact (G.edist_triangle (u := a'.getD o) (v := b'.getD o) (w := c'.getD o)).trans
      ((add_le_add hstep ih).trans_eq (by simp [add_comm]))
private def attachLeaf_cbIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {o₁ : V} {o₂ : W} {r : ℕ} (hr : 1 ≤ r)
    (e : PointedIso (G.closedBallGraph o₁ r) (G.closedBallRoot o₁ r)
      (H.closedBallGraph o₂ r) (H.closedBallRoot o₂ r)) :
    PointedIso ((attachLeaf G o₁).closedBallGraph (some o₁) r)
      ((attachLeaf G o₁).closedBallRoot (some o₁) r)
      ((attachLeaf H o₂).closedBallGraph (some o₂) r)
      ((attachLeaf H o₂).closedBallRoot (some o₂) r) := by
  have hn1 : none ∈ (attachLeaf G o₁).closedBallSet (some o₁) r :=
    (edist_eq_one_iff_adj.mpr (show (attachLeaf G o₁).Adj (some o₁) none from rfl)).le.trans
      (Nat.one_le_cast.mpr hr)
  have hn2 : none ∈ (attachLeaf H o₂).closedBallSet (some o₂) r :=
    (edist_eq_one_iff_adj.mpr (show (attachLeaf H o₂).Adj (some o₂) none from rfl)).le.trans
      (Nat.one_le_cast.mpr hr)
  let f : (attachLeaf G o₁).closedBallSet (some o₁) r →
      (attachLeaf H o₂).closedBallSet (some o₂) r
    | ⟨none, _⟩ => ⟨none, hn2⟩
    | ⟨some a, _⟩ => ⟨some (e ⟨a, by rwa [mem_closedBallSet, ← attachLeaf_edist_some]⟩).1,
        by rw [mem_closedBallSet, attachLeaf_edist_some]; exact (e _).2⟩
  let g : (attachLeaf H o₂).closedBallSet (some o₂) r →
      (attachLeaf G o₁).closedBallSet (some o₁) r
    | ⟨none, _⟩ => ⟨none, hn1⟩
    | ⟨some b, _⟩ => ⟨some (e.symm ⟨b, by rwa [mem_closedBallSet, ← attachLeaf_edist_some]⟩).1,
        by rw [mem_closedBallSet, attachLeaf_edist_some]; exact (e.symm _).2⟩
  have hroot : (e (G.closedBallRoot o₁ r)).1 = o₂ := congrArg Subtype.val e.map_root
  have hns : ∀ x : G.closedBallSet o₁ r, (e x).1 = o₂ ↔ x.1 = o₁ := fun x ↦
    ⟨fun h ↦ congrArg Subtype.val (e.toIso.injective (Subtype.ext (h.trans hroot.symm))),
     fun h ↦ (congrArg (fun y ↦ (e y).1)
       (show x = G.closedBallRoot o₁ r from Subtype.ext h)).trans hroot⟩
  exact
    { toIso :=
        { toEquiv := ⟨f, g, fun u ↦ by
              rcases u with ⟨_ | _, _⟩
              exacts [rfl,
                Subtype.ext (congrArg some (congrArg Subtype.val (e.symm_apply_apply _)))],
            fun u ↦ by
              rcases u with ⟨_ | _, _⟩
              exacts [rfl,
                Subtype.ext (congrArg some (congrArg Subtype.val (e.apply_symm_apply _)))]⟩
          map_rel_iff' := by
            rintro ⟨_ | a, _⟩ ⟨_ | b, _⟩; exacts [Iff.rfl, hns _, hns _, e.map_adj_iff] }
      map_root' := Subtype.ext (congrArg some (congrArg Subtype.val e.map_root)) }
private lemma cb_adj_edist {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {o₁ u : V} {o₂ : W} {r : ℕ} (hu : G.Adj o₁ u)
    (f : (G.closedBallGraph o₁ (r + 1)) ≃g (H.closedBallGraph o₂ (r + 1)))
    (u' : G.closedBallSet o₁ (r + 1)) (hu' : u'.1 = u) (z : G.closedBallSet u r) :
    have hz : z.1 ∈ G.closedBallSet o₁ (r + 1) :=
      G.edist_triangle.trans (add_le_add (edist_eq_one_iff_adj.mpr hu).le z.2) |>.trans_eq
        (by rw [add_comm]; norm_cast)
    H.edist (f u').1 (f ⟨z.1, hz⟩).1 ≤ r := by
  intro hz
  let emb : G.closedBallGraph u r →g G.closedBallGraph o₁ (r + 1) :=
    ⟨fun x ↦ ⟨x.1, G.edist_triangle.trans (add_le_add (edist_eq_one_iff_adj.mpr hu).le x.2)
      |>.trans_eq (by rw [add_comm]; norm_cast)⟩, fun h ↦ h⟩
  have hu_eq : emb (G.closedBallRoot u r) = u' := Subtype.ext hu'.symm
  have hed : (G.closedBallGraph o₁ (r + 1)).edist u' ⟨z.1, hz⟩ ≤ r :=
    hu_eq ▸ (SimpleGraph.Hom.edist_le emb (G.closedBallRoot u r) z).trans
      ((edist_closedBallGraph_root G u r z).trans_le z.2)
  exact ((Embedding.induce _).toHom.edist_le _ _).trans ((f.edist_eq u' ⟨z.1, hz⟩).trans_le hed)
private def cb_nbIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {o₁ : V} {o₂ : W} {r : ℕ}
    (e : PointedIso (G.closedBallGraph o₁ (r + 1)) (G.closedBallRoot o₁ (r + 1))
      (H.closedBallGraph o₂ (r + 1)) (H.closedBallRoot o₂ (r + 1))) {u : V} (hu : G.Adj o₁ u) :
    let u' : G.closedBallSet o₁ (r + 1) :=
      ⟨u, (edist_eq_one_iff_adj.mpr hu).le.trans (by norm_cast; omega)⟩
    PointedIso (G.closedBallGraph u r) (G.closedBallRoot u r)
      (H.closedBallGraph (e u').1 r) (H.closedBallRoot (e u').1 r) := by
  intro u'
  have hua : H.Adj o₂ (e u').1 := by
    have h := e.map_adj_iff.mpr
      (show (G.closedBallGraph o₁ (r + 1)).Adj (G.closedBallRoot o₁ (r + 1)) u' from hu)
    rwa [e.map_root] at h
  exact
    { toIso :=
        { toEquiv := ⟨fun z ↦ ⟨(e ⟨z.1, _⟩).1, cb_adj_edist hu e.toIso u' rfl z⟩,
            fun z ↦ ⟨(e.symm ⟨z.1, _⟩).1, by
              simpa [PointedIso.coe_toIso, e.symm_apply_apply] using
                cb_adj_edist hua e.symm.toIso (e u') rfl z⟩,
            fun _ ↦ Subtype.ext (by dsimp only; exact congrArg Subtype.val (e.symm_apply_apply _)),
            fun _ ↦ Subtype.ext (by dsimp only; exact congrArg Subtype.val (e.apply_symm_apply _))⟩
          map_rel_iff' := fun {_ _} ↦ by
            dsimp only [Equiv.coe_fn_mk, closedBallGraph_adj]; exact e.map_adj_iff }
      map_root' := rfl }
/-- Clamping of a real parameter `p` into `[0, 1]` for totalized probability kernels. -/
def clampProbR (p : ℝ) : ℝ := min 1 (max 0 p)
/-- `clampProbR p` is nonnegative. -/
theorem clampProbR_nonneg (p : ℝ) : 0 ≤ clampProbR p := le_min zero_le_one (le_max_left 0 p)
/-- `clampProbR p` is at most `1`. -/
theorem clampProbR_le_one (p : ℝ) : clampProbR p ≤ 1 := min_le_left 1 _
/-- `clampProbR p = p` whenever `0 ≤ p` and `p ≤ 1`. -/
@[simp] theorem clampProbR_eq_self {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : clampProbR p = p := by
  rw [clampProbR, max_eq_right hp₀, min_eq_right hp₁]
private noncomputable def bgrwStepGraph {V : Type*} [Countable V] (p : ℝ) (G : SimpleGraph V)
    (hTree : G.IsTree) (hlf : G.IsLocallyFinite) (o : V) : Measure RootedTreeClass :=
  let hT' := attachLeaf_isTree hTree o; let hlf' := attachLeaf_isLocallyFinite hlf o
  ENNReal.ofReal (clampProbR p) • ((((hlf' (some o)).toFinset.card : ℝ≥0∞)⁻¹) •
      ∑ u ∈ (hlf' (some o)).toFinset, Measure.dirac (mkTreeClass _ hT' hlf' u)) +
    ENNReal.ofReal (1 - clampProbR p) •
      if (hlf o).toFinset.card = 0 then Measure.dirac (mkTreeClass G hTree hlf o)
      else (((hlf o).toFinset.card : ℝ≥0∞)⁻¹) •
        ∑ u ∈ (hlf o).toFinset, Measure.dirac (mkTreeClass G hTree hlf u)
private lemma fsum_meas {ι α : Type*} [MeasurableSpace α] (s : Finset ι) (μ : ι → Measure α)
    (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
private lemma unif_dirac_univ {ι : Type*} (s : Finset ι) (hs : 0 < s.card)
    (g : ι → RootedTreeClass) :
    (((s.card : ℝ≥0∞)⁻¹) • ∑ i ∈ s, Measure.dirac (g i)) Set.univ = 1 := by
  rw [smul_apply, smul_eq_mul, fsum_meas]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)
private lemma bgrwStepGraph_isProb {V : Type*} [Countable V] (p : ℝ) (G : SimpleGraph V)
    (hT : G.IsTree) (hlf : G.IsLocallyFinite) (o : V) :
    IsProbabilityMeasure (bgrwStepGraph p G hT hlf o) := by
  constructor; dsimp only [bgrwStepGraph]
  have hconv : ∀ (a b : ℝ≥0∞) (μ₁ μ₂ : Measure RootedTreeClass),
      μ₁ Set.univ = 1 → μ₂ Set.univ = 1 → (a • μ₁ + b • μ₂) Set.univ = a + b :=
    fun _ _ _ _ h1 h2 ↦ by
      rw [add_apply, smul_apply, smul_apply, h1, h2, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  rw [hconv _ _ _ _
    (unif_dirac_univ _
      (Finset.card_pos.mpr ⟨none, (attachLeaf_isLocallyFinite hlf o (some o)).mem_toFinset.mpr rfl⟩)
      _)
    (by split_ifs with h0; exacts [by simp, unif_dirac_univ _ (Nat.pos_of_ne_zero h0) _]),
    ← ENNReal.ofReal_add (clampProbR_nonneg p) (sub_nonneg.mpr (clampProbR_le_one p)),
    add_sub_cancel, ENNReal.ofReal_one]
private lemma bgrwStepGraph_nb_sum {U₁ U₂ : Type*} [Countable U₁] [Countable U₂]
    {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂} {r₁ : U₁} {r₂ : U₂}
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) (hf₁ : G₁.IsLocallyFinite) (hf₂ : G₂.IsLocallyFinite)
    (iso : PointedIso G₁ r₁ G₂ r₂) :
    (hf₁ r₁).toFinset.card = (hf₂ r₂).toFinset.card ∧
      ∑ u ∈ (hf₁ r₁).toFinset, Measure.dirac (mkTreeClass G₁ hG₁ hf₁ u) =
        ∑ v ∈ (hf₂ r₂).toFinset, Measure.dirac (mkTreeClass G₂ hG₂ hf₂ v) := by
  have hcard : (hf₁ r₁).toFinset.card = (hf₂ r₂).toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ (hf₁ r₁), ← Set.ncard_eq_toFinset_card _ (hf₂ r₂),
      ncard_nb_eq_iso' iso.toIso r₁, PointedIso.coe_toIso, iso.map_root]
  refine ⟨hcard, Finset.sum_bij (fun u _ ↦ iso u) (fun u hu ↦ ?_)
    (fun _ _ _ _ h ↦ iso.toIso.injective h) (fun v hv ↦ ?_) (fun _ _ ↦ congrArg Measure.dirac
      (mkTreeClass_eq_of_pointedIso hG₁ hG₂ hf₁ hf₂ { toIso := iso.toIso, map_root' := rfl }))⟩
  · rw [Set.Finite.mem_toFinset, mem_neighborSet]
    have h1 := iso.map_adj_iff.mpr ((Set.Finite.mem_toFinset _).mp hu); rwa [iso.map_root] at h1
  · refine ⟨iso.symm v, ?_, iso.apply_symm_apply v⟩; rw [Set.Finite.mem_toFinset, mem_neighborSet]
    have h1 := iso.symm.map_adj_iff.mpr ((Set.Finite.mem_toFinset _).mp hv)
    rwa [iso.symm.map_root] at h1
private lemma bgrwStepGraph_iso {V W : Type*} [Countable V] [Countable W] (p : ℝ)
    {G : SimpleGraph V} {H : SimpleGraph W} {o₁ : V} {o₂ : W}
    (hT₁ : G.IsTree) (hT₂ : H.IsTree) (hlf₁ : G.IsLocallyFinite) (hlf₂ : H.IsLocallyFinite)
    (e : PointedIso G o₁ H o₂) :
    bgrwStepGraph p G hT₁ hlf₁ o₁ = bgrwStepGraph p H hT₂ hlf₂ o₂ := by
  obtain ⟨hc1, hs1⟩ := bgrwStepGraph_nb_sum (attachLeaf_isTree hT₁ o₁) (attachLeaf_isTree hT₂ o₂)
    (attachLeaf_isLocallyFinite hlf₁ o₁) (attachLeaf_isLocallyFinite hlf₂ o₂) (attachLeafIso e)
  obtain ⟨hc2, hs2⟩ := bgrwStepGraph_nb_sum hT₁ hT₂ hlf₁ hlf₂ e; dsimp only [bgrwStepGraph]
  rw [hc1, hs1, hc2, hs2, mkTreeClass_eq_of_pointedIso hT₁ hT₂ hlf₁ hlf₂ e]
private noncomputable def bgrwStep (p : ℝ) (x : RootedTreeClass) : Measure RootedTreeClass :=
  let y := (RootedCountableClass.exists_rep x.1.1).choose
  let hy := (RootedCountableClass.exists_rep x.1.1).choose_spec
  bgrwStepGraph p y.graph (by have h := x.2; rwa [← hy, isTreeCountableClass_mk] at h)
    (by have h := x.1.2; rwa [← hy, RootedCountableClass.isLocallyFinite_mk] at h) y.root
private lemma bgrwStep_rep (p : ℝ) {x : RootedTreeClass} {y : RootedCountableGraph}
    (hy : RootedCountableClass.mk y = x.1.1) (hT : y.graph.IsTree)
    (hlf : y.graph.IsLocallyFinite) : bgrwStep p x = bgrwStepGraph p y.graph hT hlf y.root := by
  unfold bgrwStep; obtain ⟨e⟩ := RootedCountableClass.mk_eq_iff.mp
    ((RootedCountableClass.exists_rep x.1.1).choose_spec.trans hy.symm)
  exact bgrwStepGraph_iso p _ hT _ hlf e
private lemma int_fsum_dirac {ι : Type*} (s : Finset ι) (g : ι → RootedTreeClass)
    (ψ : RootedTreeClass → ℝ) : Integrable ψ (∑ i ∈ s, Measure.dirac (g i)) ∧
      ∫ z, ψ z ∂(∑ i ∈ s, Measure.dirac (g i)) = ∑ i ∈ s, ψ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨(integrable_dirac (by simp)).add_measure ih.1,
      by rw [integral_add_measure (integrable_dirac (by simp)) ih.1, integral_dirac, ih.2]⟩
private lemma bgrwStep_int_rep (p : ℝ) {x : RootedTreeClass} {y : RootedCountableGraph}
    (hy : RootedCountableClass.mk y = x.1.1) (hT : y.graph.IsTree)
    (hlf : y.graph.IsLocallyFinite) (ψ : RootedTreeClass → ℝ) :
    ∫ z, ψ z ∂(bgrwStep p x) =
      clampProbR p *
        ((((attachLeaf_isLocallyFinite hlf y.root (some y.root)).toFinset.card : ℝ)⁻¹) *
          ∑ u ∈ (attachLeaf_isLocallyFinite hlf y.root (some y.root)).toFinset,
            ψ (mkTreeClass _ (attachLeaf_isTree hT y.root)
              (attachLeaf_isLocallyFinite hlf y.root) u)) +
      (1 - clampProbR p) * if (hlf y.root).toFinset.card = 0 then ψ x
        else (((hlf y.root).toFinset.card : ℝ)⁻¹) *
          ∑ u ∈ (hlf y.root).toFinset, ψ (mkTreeClass y.graph hT hlf u) := by
  rw [bgrwStep_rep p hy hT hlf]; dsimp only [bgrwStepGraph]
  let N := (hlf y.root).toFinset
  let N' := (attachLeaf_isLocallyFinite hlf y.root (some y.root)).toFinset
  let f' := fun u ↦ mkTreeClass _ (attachLeaf_isTree hT y.root)
    (attachLeaf_isLocallyFinite hlf y.root) u
  let f := fun u ↦ mkTreeClass y.graph hT hlf u
  have hNp : 0 < N'.card := Finset.card_pos.mpr
    ⟨none, (attachLeaf_isLocallyFinite hlf y.root (some y.root)).mem_toFinset.mpr rfl⟩
  have hi1 : Integrable ψ
      (ENNReal.ofReal (clampProbR p) • (((N'.card : ℝ≥0∞)⁻¹) • ∑ u ∈ N', Measure.dirac (f' u))) :=
    ((int_fsum_dirac N' f' ψ).1.smul_measure (ENNReal.inv_ne_top.mpr (by positivity))).smul_measure
      ENNReal.ofReal_ne_top
  have hi2 : Integrable ψ (ENNReal.ofReal (1 - clampProbR p) •
      if N.card = 0 then Measure.dirac (f y.root)
      else ((N.card : ℝ≥0∞)⁻¹) • ∑ u ∈ N, Measure.dirac (f u)) := by
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top; split_ifs with h0
    exacts [integrable_dirac (by simp),
      (int_fsum_dirac N f ψ).1.smul_measure (ENNReal.inv_ne_top.mpr (by positivity))]
  rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
    integral_smul_measure, (int_fsum_dirac N' f' ψ).2, ENNReal.toReal_ofReal (clampProbR_nonneg p),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (clampProbR_le_one p)), ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  congr 1; congr 1; split_ifs with h0
  · rw [integral_dirac]; congr 1; exact Subtype.ext (Subtype.ext (by
      rw [mkTreeClass_val, ← hy, RootedCountableClass.mk_eq_iff]
      exact ⟨(RootedCountableGraph.ofCountablePointedIso y.graph hT.connected y.root).symm⟩))
  · rw [integral_smul_measure, (int_fsum_dirac N f ψ).2, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, smul_eq_mul]
private lemma bgrwStep_nb_avg {V W : Type*} [Countable V] [Countable W]
    {G : SimpleGraph V} {H : SimpleGraph W} {o₁ : V} {o₂ : W} {r : ℕ} {ψ : RootedTreeClass → ℝ}
    {δ : ℝ} (hψ : ∀ z₁ z₂, treeBall r z₁ = treeBall r z₂ → |ψ z₁ - ψ z₂| ≤ δ)
    (hG : G.IsTree) (hH : H.IsTree) (hfG : G.IsLocallyFinite) (hfH : H.IsLocallyFinite)
    (eb : PointedIso (G.closedBallGraph o₁ (r + 1)) (G.closedBallRoot o₁ (r + 1))
      (H.closedBallGraph o₂ (r + 1)) (H.closedBallRoot o₂ (r + 1))) :
    (hfG o₁).toFinset.card = (hfH o₂).toFinset.card ∧ (0 < (hfG o₁).toFinset.card →
      |(((hfG o₁).toFinset.card : ℝ)⁻¹) * ∑ u ∈ (hfG o₁).toFinset, ψ (mkTreeClass G hG hfG u) -
       (((hfH o₂).toFinset.card : ℝ)⁻¹) *
         ∑ v ∈ (hfH o₂).toFinset, ψ (mkTreeClass H hH hfH v)| ≤ δ) := by
  let N₁ := (hfG o₁).toFinset; let N₂ := (hfH o₂).toFinset
  let toB : ∀ u ∈ N₁, G.closedBallSet o₁ (r + 1) := fun u hu ↦
    ⟨u, (edist_eq_one_iff_adj.mpr ((Set.Finite.mem_toFinset _).mp hu)).le.trans
      (by norm_cast; omega)⟩
  let mapN : ∀ u ∈ N₁, W := fun u hu ↦ (eb (toB u hu)).1
  have hmem : ∀ u (hu : u ∈ N₁), mapN u hu ∈ N₂ := fun u hu ↦ by
    rw [Set.Finite.mem_toFinset, mem_neighborSet]
    have h1 := eb.map_adj_iff.mpr (show (G.closedBallGraph o₁ (r + 1)).Adj
      (G.closedBallRoot o₁ (r + 1)) (toB u hu) from (Set.Finite.mem_toFinset _).mp hu)
    rwa [eb.map_root] at h1
  have hinj : ∀ u₁ (h₁ : u₁ ∈ N₁) u₂ (h₂ : u₂ ∈ N₁), mapN u₁ h₁ = mapN u₂ h₂ → u₁ = u₂ :=
    fun _ _ _ _ heq ↦ congrArg Subtype.val (eb.toIso.injective (Subtype.ext heq))
  have hsurj : ∀ v ∈ N₂, ∃ u, ∃ (hu : u ∈ N₁), mapN u hu = v := fun v hv ↦ by
    let v' : H.closedBallSet o₂ (r + 1) :=
      ⟨v, (edist_eq_one_iff_adj.mpr ((Set.Finite.mem_toFinset _).mp hv)).le.trans
        (by norm_cast; omega)⟩
    have hu_a : G.Adj o₁ (eb.symm v').1 := by
      have h1 := eb.symm.map_adj_iff.mpr (show (H.closedBallGraph o₂ (r + 1)).Adj
        (H.closedBallRoot o₂ (r + 1)) v' from (Set.Finite.mem_toFinset _).mp hv)
      rwa [eb.symm.map_root] at h1
    exact ⟨(eb.symm v').1, (Set.Finite.mem_toFinset _).mpr hu_a,
      congrArg Subtype.val (eb.apply_symm_apply v')⟩
  have hcard := Finset.card_bij mapN hmem hinj hsurj
  refine ⟨hcard, fun hpos ↦ ?_⟩
  change |((N₁.card : ℝ)⁻¹) * _ - ((N₂.card : ℝ)⁻¹) * _| ≤ δ
  rw [← hcard, ← mul_sub, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg _)]
  have hseq : ∑ u ∈ N₁.attach, ψ (mkTreeClass H hH hfH (mapN u.1 u.2)) =
      ∑ v ∈ N₂, ψ (mkTreeClass H hH hfH v) :=
    Finset.sum_bij (fun u _ ↦ mapN u.1 u.2) (fun u _ ↦ hmem u.1 u.2)
      (fun a _ b _ h ↦ Subtype.ext (hinj a.1 a.2 b.1 b.2 h))
      (fun v hv ↦ let ⟨u, hu, he⟩ := hsurj v hv; ⟨⟨u, hu⟩, Finset.mem_attach _ _, he⟩)
      (fun _ _ ↦ rfl)
  rw [← Finset.sum_attach N₁ (fun u ↦ ψ (mkTreeClass G hG hfG u)), ← hseq, ← Finset.sum_sub_distrib]
  have hle : |∑ u ∈ N₁.attach,
      (ψ (mkTreeClass G hG hfG u.1) - ψ (mkTreeClass H hH hfH (mapN u.1 u.2)))| ≤
        (N₁.card : ℝ) * δ :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun u _ ↦ hψ _ _
      (treeBall_eq_iff.mpr (by
        let gG := RootedCountableGraph.ofCountable G hG.connected u.1
        let eG := RootedCountableGraph.ofCountablePointedIso G hG.connected u.1
        let gH := RootedCountableGraph.ofCountable H hH.connected (mapN u.1 u.2)
        let eH := RootedCountableGraph.ofCountablePointedIso H hH.connected (mapN u.1 u.2)
        simp only [mkTreeClass_val, RootedCountableClass.ballClass_mk,
          RootedCountableClass.mk_eq_iff]
        exact ⟨(gG.closedBallPointedIso r).trans <| (eG.symm.restrictClosedBall r).trans <|
          (cb_nbIso eb ((Set.Finite.mem_toFinset _).mp u.2)).trans <|
          (eH.restrictClosedBall r).trans (gH.closedBallPointedIso r).symm⟩))).trans (by simp))
  have hc_pos : (0 : ℝ) < (N₁.card : ℝ) := Nat.cast_pos.mpr hpos
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by field_simp)
private lemma bgrwStep_coupling (p : ℝ) {r : ℕ} {x₁ x₂ : RootedTreeClass}
    (hball : treeBall (r + 1) x₁ = treeBall (r + 1) x₂) (ψ : RootedTreeClass → ℝ) {δ : ℝ}
    (hψ : ∀ z₁ z₂, treeBall r z₁ = treeBall r z₂ → |ψ z₁ - ψ z₂| ≤ δ) :
    |∫ z, ψ z ∂(bgrwStep p x₁) - ∫ z, ψ z ∂(bgrwStep p x₂)| ≤ δ := by
  obtain ⟨y₁, hy₁⟩ := RootedCountableClass.exists_rep x₁.1.1
  obtain ⟨y₂, hy₂⟩ := RootedCountableClass.exists_rep x₂.1.1
  have hT₁ : y₁.graph.IsTree := by have h := x₁.2; rwa [← hy₁, isTreeCountableClass_mk] at h
  have hT₂ : y₂.graph.IsTree := by have h := x₂.2; rwa [← hy₂, isTreeCountableClass_mk] at h
  have hlf₁ : y₁.graph.IsLocallyFinite := by
    have h := x₁.1.2; rwa [← hy₁, RootedCountableClass.isLocallyFinite_mk] at h
  have hlf₂ : y₂.graph.IsLocallyFinite := by
    have h := x₂.1.2; rwa [← hy₂, RootedCountableClass.isLocallyFinite_mk] at h
  obtain ⟨e₀⟩ := RootedCountableClass.mk_eq_iff.mp (by
    simpa [treeBall_val, ← hy₁, ← hy₂, RootedCountableClass.ballClass_mk] using
      congrArg (fun z : RootedTreeClass ↦ z.1.1) hball)
  let e := (y₁.closedBallPointedIso (r + 1)).symm.trans (e₀.trans (y₂.closedBallPointedIso (r + 1)))
  obtain ⟨_, h1⟩ := bgrwStep_nb_avg hψ (attachLeaf_isTree hT₁ y₁.root)
    (attachLeaf_isTree hT₂ y₂.root) (attachLeaf_isLocallyFinite hlf₁ y₁.root)
    (attachLeaf_isLocallyFinite hlf₂ y₂.root) (attachLeaf_cbIso (by omega) e)
  obtain ⟨hc2, h2⟩ := bgrwStep_nb_avg hψ hT₁ hT₂ hlf₁ hlf₂ e
  have h1' := h1 (Finset.card_pos.mpr
    ⟨none, (attachLeaf_isLocallyFinite hlf₁ y₁.root (some y₁.root)).mem_toFinset.mpr rfl⟩)
  have h2' : |(if (hlf₁ y₁.root).toFinset.card = 0 then ψ x₁
        else (((hlf₁ y₁.root).toFinset.card : ℝ)⁻¹) *
          ∑ u ∈ (hlf₁ y₁.root).toFinset, ψ (mkTreeClass y₁.graph hT₁ hlf₁ u)) -
      (if (hlf₂ y₂.root).toFinset.card = 0 then ψ x₂
        else (((hlf₂ y₂.root).toFinset.card : ℝ)⁻¹) *
          ∑ u ∈ (hlf₂ y₂.root).toFinset, ψ (mkTreeClass y₂.graph hT₂ hlf₂ u))| ≤ δ := by
    by_cases h0 : (hlf₁ y₁.root).toFinset.card = 0
    · simp only [h0, hc2 ▸ h0, ↓reduceIte]
      exact hψ x₁ x₂ (by
        rw [← treeBall_treeBall (Nat.le_succ r) x₁, ← treeBall_treeBall (Nat.le_succ r) x₂, hball])
    · simp only [h0, (show (hlf₂ y₂.root).toFinset.card ≠ 0 from hc2 ▸ h0), ↓reduceIte]
      exact h2 (Nat.pos_of_ne_zero h0)
  rw [bgrwStep_int_rep p hy₁ hT₁ hlf₁ ψ, bgrwStep_int_rep p hy₂ hT₂ hlf₂ ψ]
  have hp0 := clampProbR_nonneg p; have hp1 := clampProbR_le_one p
  have hsp : ∀ a₁ a₂ b₁ b₂ : ℝ, (clampProbR p * a₁ + (1 - clampProbR p) * b₁) -
      (clampProbR p * a₂ + (1 - clampProbR p) * b₂) =
        clampProbR p * (a₁ - a₂) + (1 - clampProbR p) * (b₁ - b₂) := fun _ _ _ _ ↦ by ring
  rw [hsp]
  calc |clampProbR p * _ + (1 - clampProbR p) * _|
      ≤ |clampProbR p * _| + |(1 - clampProbR p) * _| := abs_add_le _ _
    _ = clampProbR p * |_| + (1 - clampProbR p) * |_| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg (sub_nonneg.mpr hp1)]
    _ ≤ clampProbR p * δ + (1 - clampProbR p) * δ :=
        add_le_add (mul_le_mul_of_nonneg_left h1' hp0)
          (mul_le_mul_of_nonneg_left h2' (sub_nonneg.mpr hp1))
    _ = δ := by ring
private lemma measurable_bgrwStep (p : ℝ) : Measurable (bgrwStep p) := by
  let _ : ∀ x, IsProbabilityMeasure (bgrwStep p x) := fun x ↦ by
    obtain ⟨y, hy⟩ := RootedCountableClass.exists_rep x.1.1
    rw [bgrwStep_rep p hy (by have h := x.2; rwa [← hy, isTreeCountableClass_mk] at h)
      (by have h := x.1.2; rwa [← hy, RootedCountableClass.isLocallyFinite_mk] at h)]
    exact bgrwStepGraph_isProb p y.graph _ _ y.root
  let Bset : Set (Set RootedTreeClass) :=
    {A | ∃ (r : ℕ) (b : RootedTreeClass), A = {z | treeBall r z = b}}
  let S : Set (Set RootedTreeClass) := insert ∅ Bset
  have hbasis : IsTopologicalBasis Bset :=
    isTopologicalBasis_of_isOpen_of_nhds
      (by rintro _ ⟨r, b, rfl⟩; exact isOpen_setOf_treeBall_eq r b)
      fun x U hx hU ↦ by
        obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU x hx
        obtain ⟨r, hexp⟩ := exists_exp_neg_lt' hε
        exact ⟨{z | treeBall r z = treeBall r x}, ⟨r, treeBall r x, rfl⟩, rfl, fun y hy ↦
          hsub (Metric.mem_ball.mpr
            ((localDist_le_exp_neg_iff.mpr (treeBall_eq_iff.mp hy)).trans_lt hexp))⟩
  have hgen : (inferInstance : MeasurableSpace RootedTreeClass) = MeasurableSpace.generateFrom S :=
    le_antisymm (by change borel _ ≤ _; rw [hbasis.borel_eq_generateFrom]
                    exact MeasurableSpace.generateFrom_mono (subset_insert _ _))
      (MeasurableSpace.generateFrom_le fun A hA ↦ by
        rcases hA with rfl | ⟨r, b, rfl⟩; exacts [.empty, measurableSet_setOf_treeBall_eq r b])
  have hpi : IsPiSystem S := by
    rintro A (rfl | ⟨r₁, b₁, rfl⟩) B (rfl | ⟨r₂, b₂, rfl⟩) hne
    · simp at hne
    · simp at hne
    · simp at hne
    · obtain ⟨z₀, hz₁, hz₂⟩ := hne; rcases le_total r₁ r₂ with hle | hle
      · refine Or.inr ⟨r₂, b₂, Subset.antisymm (fun _ h ↦ h.2) (fun z hz ↦ ⟨?_, hz⟩)⟩
        change treeBall r₁ z = b₁
        rw [← treeBall_treeBall hle z, hz, ← hz₂, treeBall_treeBall hle z₀, hz₁]
      · refine Or.inr ⟨r₁, b₁, Subset.antisymm (fun _ h ↦ h.1) (fun z hz ↦ ⟨hz, ?_⟩)⟩
        change treeBall r₂ z = b₂
        rw [← treeBall_treeBall hle z, hz, ← hz₁, treeBall_treeBall hle z₀, hz₂]
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hgen hpi ?_
  rintro A (rfl | ⟨r, b, rfl⟩)
  · simp only [measure_empty]; exact measurable_const
  · classical
    let ind : RootedTreeClass → ℝ := fun z ↦ if treeBall r z = b then 1 else 0
    have hloc : IsRLocal (r + 1) (fun x ↦ ∫ z, ind z ∂(bgrwStep p x)) := fun x ↦ by
      have hc := bgrwStep_coupling p (treeBall_idem (r + 1) x) ind fun z₁ z₂ hz ↦ by
        rw [show ind z₁ = ind z₂ by dsimp [ind]; rw [hz], sub_self, abs_zero]
      linarith [abs_nonpos_iff.mp hc]
    have heq : (fun x ↦ bgrwStep p x {z | treeBall r z = b}) =
        fun x ↦ ENNReal.ofReal (∫ z, ind z ∂(bgrwStep p x)) := by
      ext x
      rw [show ind = Set.indicator {z : RootedTreeClass | treeBall r z = b} (fun _ ↦ (1 : ℝ)) by
          ext; simp [ind, Set.indicator],
        integral_indicator_const _ (measurableSet_setOf_treeBall_eq r b), smul_eq_mul, mul_one,
        Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [heq]; exact ENNReal.measurable_ofReal.comp hloc.measurable
/-- Quotient BGRW Markov transition kernel `K_p` on `RootedTreeClass` (`𝒯_*`). -/
noncomputable def treeBGRWKernel (p : ℝ) : Kernel RootedTreeClass RootedTreeClass :=
  ⟨bgrwStep p, measurable_bgrwStep p⟩
/-- `treeBGRWKernel p` is a Markov kernel for every real parameter `p`. -/
instance instIsMarkovKernelTreeBGRWKernel (p : ℝ) : IsMarkovKernel (treeBGRWKernel p) :=
  ⟨fun x ↦ by
    obtain ⟨y, hy⟩ := RootedCountableClass.exists_rep x.1.1
    change IsProbabilityMeasure (bgrwStep p x)
    rw [bgrwStep_rep p hy (by have h := x.2; rwa [← hy, isTreeCountableClass_mk] at h)
      (by have h := x.1.2; rwa [← hy, RootedCountableClass.isLocallyFinite_mk] at h)]
    exact bgrwStepGraph_isProb p y.graph _ _ y.root⟩
/-- Explicit evaluation of `treeBGRWKernel p` on `mkTreeClass G hTree hlf o`. -/
theorem treeBGRWKernel_mkTreeClass {V : Type*} [Countable V] (p : ℝ) (G : SimpleGraph V)
    (hTree : G.IsTree) (hlf : G.IsLocallyFinite) (o : V) :
    treeBGRWKernel p (mkTreeClass G hTree hlf o) =
      ENNReal.ofReal (clampProbR p) •
        ((((attachLeaf_isLocallyFinite hlf o (some o)).toFinset.card : ℝ≥0∞)⁻¹) •
          ∑ u ∈ (attachLeaf_isLocallyFinite hlf o (some o)).toFinset,
            Measure.dirac (mkTreeClass _ (attachLeaf_isTree hTree o)
              (attachLeaf_isLocallyFinite hlf o) u)) +
      ENNReal.ofReal (1 - clampProbR p) •
        if (hlf o).toFinset.card = 0 then Measure.dirac (mkTreeClass G hTree hlf o)
        else (((hlf o).toFinset.card : ℝ≥0∞)⁻¹) •
          ∑ u ∈ (hlf o).toFinset, Measure.dirac (mkTreeClass G hTree hlf u) := by
  let g := RootedCountableGraph.ofCountable G hTree.connected o
  let iso := RootedCountableGraph.ofCountablePointedIso G hTree.connected o
  have hTg : g.graph.IsTree := iso.toIso.isTree_iff.mp hTree
  have hlfg : g.graph.IsLocallyFinite := iso.toIso.isLocallyFinite_iff.mp hlf
  change bgrwStep p (mkTreeClass G hTree hlf o) = bgrwStepGraph p G hTree hlf o
  exact (bgrwStep_rep p (mkTreeClass_val G hTree hlf o).symm hTg hlfg).trans
    (bgrwStepGraph_iso p hTg hTree hlfg hlf iso.symm)
private lemma abs_int_sub_le {μ₁ μ₂ : Measure RootedTreeClass}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {ψ : RootedTreeClass → ℝ} {B C : ℝ} (hc : Continuous ψ) (hB : ∀ x, |ψ x| ≤ B)
    (hC : ∀ x y, |ψ x - ψ y| ≤ C) : |∫ y, ψ y ∂μ₁ - ∫ y, ψ y ∂μ₂| ≤ C := by
  have hi1 := Integrable.of_bound (μ := μ₁) hc.aestronglyMeasurable B
    (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hB y)
  have hi2 := Integrable.of_bound (μ := μ₂) hc.aestronglyMeasurable B
    (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hB y)
  have hinner : ∀ y, ‖ψ y - ∫ z, ψ z ∂μ₂‖ ≤ C := fun y ↦ by
    rw [show ψ y - ∫ z, ψ z ∂μ₂ = ∫ z, (ψ y - ψ z) ∂μ₂ by
      rw [integral_sub (integrable_const _) hi2, integral_const, probReal_univ, one_smul]]
    simpa [probReal_univ] using norm_integral_le_of_norm_le_const (f := fun z ↦ ψ y - ψ z) (C := C)
      (ae_of_all μ₂ fun z ↦ by simpa [Real.norm_eq_abs] using hC y z)
  rw [show ∫ y, ψ y ∂μ₁ - ∫ y, ψ y ∂μ₂ = ∫ y, (ψ y - ∫ z, ψ z ∂μ₂) ∂μ₁ by
    rw [integral_sub hi1 (integrable_const _), integral_const, probReal_univ, one_smul],
    ← Real.norm_eq_abs]
  simpa [probReal_univ] using norm_integral_le_of_norm_le_const (f := fun y ↦ ψ y - ∫ z, ψ z ∂μ₂)
    (C := C) (ae_of_all μ₁ hinner)
private lemma abs_int_treeBGRWKernel_le (p : ℝ) {B : ℝ} {ψ : RootedTreeClass → ℝ}
    (hB : ∀ x, |ψ x| ≤ B) (x : RootedTreeClass) : |∫ y, ψ y ∂(treeBGRWKernel p x)| ≤ B := by
  simpa [probReal_univ] using norm_integral_le_of_norm_le_const (f := ψ) (C := B)
    (ae_of_all (treeBGRWKernel p x) fun y ↦ by simpa [Real.norm_eq_abs] using hB y)
/-- `treeBGRWKernel p` preserves boundedness (with the same bound `B`) and Lipschitz continuity
with respect to `dist` (multiplying the Lipschitz constant by `e`). -/
theorem bounded_and_lipschitzWith_integral_treeBGRWKernel (p : ℝ) {B : ℝ} {K : ℝ≥0}
    {ψ : RootedTreeClass → ℝ} (hB : ∀ x, |ψ x| ≤ B) (hK : LipschitzWith K ψ) :
    (∀ x, |∫ y, ψ y ∂(treeBGRWKernel p x)| ≤ B) ∧
      LipschitzWith (⟨Real.exp 1, (Real.exp_pos 1).le⟩ * K)
        (fun x ↦ ∫ y, ψ y ∂(treeBGRWKernel p x)) := by
  refine ⟨abs_int_treeBGRWKernel_le p hB, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  rw [Real.dist_eq]; by_cases h1 : x₁ = x₂
  · subst h1; simp
  · by_cases hb1 : treeBall 1 x₁ = treeBall 1 x₂
    · obtain ⟨r, hball, hne⟩ := exists_treeBall_eq_and_ballClass_ne h1 hb1
      have hdist : dist x₁ x₂ = Real.exp (-((r + 1 : ℕ) : ℝ)) :=
        localDist_eq_exp_neg (treeBall_eq_iff.mp hball) hne
      have hstep := bgrwStep_coupling p hball ψ fun z₁ z₂ hz ↦ by
        rw [← Real.dist_eq]; exact (hK.dist_le_mul z₁ z₂).trans (mul_le_mul_of_nonneg_left
          (localDist_le_exp_neg_iff.mpr (treeBall_eq_iff.mp hz)) K.coe_nonneg)
      exact hstep.trans_eq (by
        rw [hdist]; push_cast; change _ = Real.exp 1 * (K : ℝ) * _
        rw [mul_comm (Real.exp 1) (K : ℝ), mul_assoc (K : ℝ), ← Real.exp_add]; congr 2; ring)
    · have hdist : dist x₁ x₂ = 1 := by
        change localDist x₁.1.1 x₂.1.1 = 1
        simpa using localDist_eq_exp_neg (RootedCountableClass.ballClass_zero_eq x₁.1.1 x₂.1.1)
          (fun h ↦ hb1 (treeBall_eq_iff.mpr h))
      have h0 := abs_int_sub_le (μ₁ := treeBGRWKernel p x₁) (μ₂ := treeBGRWKernel p x₂)
        hK.continuous hB fun y₁ y₂ ↦ by
          rw [← Real.dist_eq]
          have hle1 : dist y₁ y₂ ≤ 1 := by
            change dist y₁.1.1 y₂.1.1 ≤ 1; simpa using (localDist_le_exp_neg_iff (r := 0)).mpr
              (RootedCountableClass.ballClass_zero_eq y₁.1.1 y₂.1.1)
          exact ((hK.dist_le_mul y₁ y₂).trans
            (mul_le_mul_of_nonneg_left hle1 K.coe_nonneg)).trans_eq (mul_one _)
      have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [hdist]
      exact h0.trans (by change (K : ℝ) ≤ Real.exp 1 * (K : ℝ) * 1; nlinarith [K.coe_nonneg])
/-- `treeBGRWKernel p` preserves boundedness (bound `B`) and Lipschitz continuity with respect to
`paperLocalDist` (multiplying the Lipschitz constant `L` by `2`). -/
theorem bounded_and_paperLocalDist_lipschitz_integral_treeBGRWKernel (p : ℝ) {B L : ℝ}
    {ψ : RootedTreeClass → ℝ} (hL : 0 ≤ L) (hB : ∀ x, |ψ x| ≤ B)
    (hLip : ∀ x y, |ψ x - ψ y| ≤ L * paperLocalDist x y) :
    (∀ x, |∫ y, ψ y ∂(treeBGRWKernel p x)| ≤ B) ∧
      ∀ x₁ x₂, |∫ y, ψ y ∂(treeBGRWKernel p x₁) - ∫ y, ψ y ∂(treeBGRWKernel p x₂)| ≤
        (2 * L) * paperLocalDist x₁ x₂ := by
  have hcont : Continuous ψ := continuous_iff_continuousAt.mpr fun x ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ by
      obtain ⟨η, hη, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp
        ((hasBasis_nhds_paperLocalDist x).mem_of_mem (show 0 < ε / (L + 1) by positivity))
      refine ⟨η, hη, fun y hy ↦ ?_⟩; rw [Real.dist_eq]
      have hlt := hsub (by simpa [Metric.mem_ball, dist_comm] using hy)
      calc |ψ y - ψ x| ≤ L * paperLocalDist x y := by rw [paperLocalDist_comm]; exact hLip y x
        _ ≤ (L + 1) * paperLocalDist x y :=
            mul_le_mul_of_nonneg_right (by linarith) (paperLocalDist_nonneg _ _)
        _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hlt (by positivity)
        _ = ε := by field_simp
  refine ⟨abs_int_treeBGRWKernel_le p hB, fun x₁ x₂ ↦ ?_⟩
  by_cases h1 : x₁ = x₂
  · subst h1; simp
  · by_cases hb1 : treeBall 1 x₁ = treeBall 1 x₂
    · obtain ⟨r, hball, hne⟩ := exists_treeBall_eq_and_ballClass_ne h1 hb1
      have hdist : paperLocalDist x₁ x₂ = 1 / (1 + ((r + 1 : ℕ) : ℝ)) :=
        paperLocalDist_eq_inv (treeBall_eq_iff.mp hball) hne
      have hstep := bgrwStep_coupling p hball ψ fun z₁ z₂ hz ↦
        (hLip z₁ z₂).trans (mul_le_mul_of_nonneg_left
          (paperLocalDist_le_inv_iff.mpr (treeBall_eq_iff.mp hz)) hL)
      have hr : 1 / (1 + (r : ℝ)) ≤ 2 * (1 / (1 + ((r + 1 : ℕ) : ℝ))) := by
        push_cast; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      rw [hdist]; exact hstep.trans ((mul_le_mul_of_nonneg_left hr hL).trans_eq (by ring))
    · have hdist : paperLocalDist x₁ x₂ = 1 := by
        simpa using paperLocalDist_eq_inv (RootedCountableClass.ballClass_zero_eq x₁.1.1 x₂.1.1)
          (fun h ↦ hb1 (treeBall_eq_iff.mpr h))
      rw [hdist, mul_one]
      exact (abs_int_sub_le hcont hB fun y z ↦ ((hLip y z).trans
        (mul_le_mul_of_nonneg_left (paperLocalDist_le_one y z) hL)).trans_eq
          (mul_one L)).trans (by linarith)

/-! ### 3. Trajectory Law, Empirical & Cesàro Measures, `τ_ℓ`, and `p`-Escapability -/

/-- Path law `ℙ_{μ, p}` of the quotient BGRW Markov chain on `ℕ → RootedTreeClass`. -/
noncomputable def treeBGRWLaw (μ : Measure RootedTreeClass) (p : ℝ) :
    Measure (ℕ → RootedTreeClass) :=
  TauCeti.Probability.markovChainLaw μ (treeBGRWKernel p)
/-- Definitional expansion of `treeBGRWLaw`. -/
theorem treeBGRWLaw_def (μ : Measure RootedTreeClass) (p : ℝ) :
    treeBGRWLaw μ p = TauCeti.Probability.markovChainLaw μ (treeBGRWKernel p) := by rfl
/-- `treeBGRWLaw μ p` is a probability measure whenever `μ` is a probability measure. -/
instance instIsProbabilityMeasureTreeBGRWLaw (μ : Measure RootedTreeClass)
    [IsProbabilityMeasure μ] (p : ℝ) : IsProbabilityMeasure (treeBGRWLaw μ p) :=
  inferInstanceAs (IsProbabilityMeasure (TauCeti.Probability.markovChainLaw μ (treeBGRWKernel p)))
/-- Time-`t` marginal of `treeBGRWLaw μ p` equals `(treeBGRWKernel p ^ t) ∘ₘ μ`. -/
theorem treeBGRWLaw_map_eval (μ : Measure RootedTreeClass) (p : ℝ) (t : ℕ) :
    (treeBGRWLaw μ p).map (fun ω ↦ ω t) = (treeBGRWKernel p ^ t) ∘ₘ μ :=
  Measure.markovChainLaw_map_eval μ (treeBGRWKernel p) t
private lemma emp_isProb (n : ℕ) (ω : ℕ → RootedTreeClass) : IsProbabilityMeasure
    ((((n : ℝ≥0∞) + 1)⁻¹) • ∑ t ∈ Finset.range (n + 1), Measure.dirac (ω t)) := by
  constructor; rw [smul_apply, smul_eq_mul, fsum_meas]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)
/-- Empirical probability measure `P̂_n(ω) = (n + 1)⁻¹ ∑_{t=0}^n δ_{ω t}` along a trajectory. -/
noncomputable def empiricalMeasure (n : ℕ) (ω : ℕ → RootedTreeClass) :
    ProbabilityMeasure RootedTreeClass :=
  ⟨(((n : ℝ≥0∞) + 1)⁻¹) • ∑ t ∈ Finset.range (n + 1), Measure.dirac (ω t), emp_isProb n ω⟩
/-- Underlying measure of `empiricalMeasure n ω`. -/
theorem empiricalMeasure_coe (n : ℕ) (ω : ℕ → RootedTreeClass) :
    (empiricalMeasure n ω : Measure RootedTreeClass) =
      (((n : ℝ≥0∞) + 1)⁻¹) • ∑ t ∈ Finset.range (n + 1), Measure.dirac (ω t) := by rfl
/-- Integral of any function `ψ` against `empiricalMeasure n ω` is the sample time average. -/
theorem empiricalMeasure_integral (n : ℕ) (ω : ℕ → RootedTreeClass) (ψ : RootedTreeClass → ℝ) :
    ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass) =
      ((n : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (n + 1), ψ (ω t) := by
  rw [empiricalMeasure_coe, integral_smul_measure, (int_fsum_dirac _ _ _).2, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one]
/-- For measurable `ψ`, the empirical average `ω ↦ ∫ x, ψ x ∂(empiricalMeasure n ω)` is
measurable on path space `ℕ → RootedTreeClass`. -/
theorem measurable_integral_empiricalMeasure (n : ℕ) {ψ : RootedTreeClass → ℝ} (hψ : Measurable ψ) :
    Measurable fun ω : ℕ → RootedTreeClass ↦
      ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass) := by
  simp_rw [empiricalMeasure_integral]
  exact (Finset.measurable_sum (Finset.range (n + 1)) fun t _ ↦
    hψ.comp (measurable_pi_apply t)).const_mul _
private lemma cesaro_isProb (μ : ProbabilityMeasure RootedTreeClass) (p : ℝ) (n : ℕ) :
    IsProbabilityMeasure ((((n : ℝ≥0∞) + 1)⁻¹) •
      ∑ t ∈ Finset.range (n + 1), (treeBGRWKernel p ^ t) ∘ₘ (μ : Measure RootedTreeClass)) := by
  constructor; rw [smul_apply, smul_eq_mul, fsum_meas]
  have h1 : ∀ t : ℕ, ((treeBGRWKernel p ^ t) ∘ₘ (μ : Measure RootedTreeClass)) Set.univ = 1 :=
    fun t ↦ by rw [← treeBGRWLaw_map_eval, Measure.map_apply (measurable_pi_apply t) .univ,
      preimage_univ, measure_univ]
  simp only [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)
/-- Cesàro mean probability measure `P_n = (n + 1)⁻¹ ∑_{t=0}^n μ K_p^t`. -/
noncomputable def cesaroMeasure (μ : ProbabilityMeasure RootedTreeClass) (p : ℝ) (n : ℕ) :
    ProbabilityMeasure RootedTreeClass :=
  ⟨(((n : ℝ≥0∞) + 1)⁻¹) •
      ∑ t ∈ Finset.range (n + 1), (treeBGRWKernel p ^ t) ∘ₘ (μ : Measure RootedTreeClass),
    cesaro_isProb μ p n⟩
/-- Underlying measure of `cesaroMeasure μ p n`. -/
theorem cesaroMeasure_coe (μ : ProbabilityMeasure RootedTreeClass) (p : ℝ) (n : ℕ) :
    (cesaroMeasure μ p n : Measure RootedTreeClass) = (((n : ℝ≥0∞) + 1)⁻¹) •
      ∑ t ∈ Finset.range (n + 1), (treeBGRWKernel p ^ t) ∘ₘ (μ : Measure RootedTreeClass) := by
  rfl
/-- Evaluation of `cesaroMeasure μ p n` on a measurable set `A` as an average of time-`t`
hitting probabilities under `treeBGRWLaw`. -/
theorem cesaroMeasure_apply (μ : ProbabilityMeasure RootedTreeClass) (p : ℝ) (n : ℕ)
    {A : Set RootedTreeClass} (hA : MeasurableSet A) :
    (cesaroMeasure μ p n : Measure RootedTreeClass) A = (((n : ℝ≥0∞) + 1)⁻¹) *
      ∑ t ∈ Finset.range (n + 1), treeBGRWLaw (μ : Measure RootedTreeClass) p {ω | ω t ∈ A} := by
  rw [cesaroMeasure_coe, smul_apply, smul_eq_mul, fsum_meas]; congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← treeBGRWLaw_map_eval, Measure.map_apply (measurable_pi_apply t) hA]; rfl
/-- Real-valued sum identity `(n + 1) P_n(A) = ∑_{t=0}^n ℙ_{μ, p}(ω_t ∈ A)` for measurable `A`. -/
theorem cesaroMeasure_real_mul (μ : ProbabilityMeasure RootedTreeClass) (p : ℝ) (n : ℕ)
    {A : Set RootedTreeClass} (hA : MeasurableSet A) :
    ((n : ℝ) + 1) * (cesaroMeasure μ p n : Measure RootedTreeClass).real A =
      ∑ t ∈ Finset.range (n + 1),
        (treeBGRWLaw (μ : Measure RootedTreeClass) p).real {ω | ω t ∈ A} := by
  rw [Measure.real, cesaroMeasure_apply μ p n hA, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top, ENNReal.toReal_natCast,
    ENNReal.toReal_one, ENNReal.toReal_sum fun t _ ↦ measure_ne_top _ _]
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]; rfl
/-- Expectation duality `∫ x, ψ x ∂(cesaroMeasure μ p n) = ∫ ω, P̂_n(ω) ψ ∂(treeBGRWLaw μ p)`
for any `ψ` integrable with respect to `cesaroMeasure μ p n`. -/
theorem cesaroMeasure_integral (μ : ProbabilityMeasure RootedTreeClass) (p : ℝ) (n : ℕ)
    {ψ : RootedTreeClass → ℝ}
    (hψ : Integrable ψ (cesaroMeasure μ p n : Measure RootedTreeClass)) :
    ∫ x, ψ x ∂(cesaroMeasure μ p n : Measure RootedTreeClass) =
      ∫ ω, (∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass))
        ∂(treeBGRWLaw (μ : Measure RootedTreeClass) p) := by
  have hc0 : (((n : ℝ≥0∞) + 1)⁻¹) ≠ 0 := ENNReal.inv_ne_zero.mpr (by finiteness)
  have hct : (((n : ℝ≥0∞) + 1)⁻¹) ≠ ⊤ := by finiteness
  rw [cesaroMeasure_coe] at hψ
  have hsum : ∀ t ∈ Finset.range (n + 1),
      Integrable ψ ((treeBGRWKernel p ^ t : Kernel _ _) ∘ₘ (μ : Measure _)) :=
    integrable_finsetSum_measure.mp ((integrable_smul_measure hc0 hct).mp hψ)
  have hpath : ∀ t ∈ Finset.range (n + 1),
      Integrable (fun ω : ℕ → RootedTreeClass ↦ ψ (ω t)) (treeBGRWLaw (μ : Measure _) p) :=
    fun t ht ↦ by
      have hm := hsum t ht; rw [← treeBGRWLaw_map_eval] at hm
      exact (integrable_map_measure hm.aestronglyMeasurable
        (measurable_pi_apply t).aemeasurable).mp hm
  rw [cesaroMeasure_coe, integral_smul_measure, integral_finsetSum_measure hsum, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one]
  simp_rw [empiricalMeasure_integral]; rw [integral_const_mul, integral_finsetSum _ hpath]
  congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hm := hsum t ht; rw [← treeBGRWLaw_map_eval] at hm ⊢
  exact integral_map (measurable_pi_apply t).aemeasurable hm.aestronglyMeasurable
/-- Expectation duality `P_n ψ = 𝔼_{μ, p}[P̂_n ψ]` for bounded measurable `ψ`. -/
theorem cesaroMeasure_integral_of_bdd (μ : ProbabilityMeasure RootedTreeClass) (p : ℝ) (n : ℕ)
    {ψ : RootedTreeClass → ℝ} (hψ : Measurable ψ) {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) :
    ∫ x, ψ x ∂(cesaroMeasure μ p n : Measure RootedTreeClass) =
      ∫ ω, (∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass))
        ∂(treeBGRWLaw (μ : Measure RootedTreeClass) p) :=
  cesaroMeasure_integral μ p n <| Integrable.of_bound hψ.aestronglyMeasurable B
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hB x)
/-- Path hitting time `τ_ℓ(ω) = inf {t ≥ 0 : [T_t, X_t]_ℓ = [Q_ℓ, ℓ]}`. -/
noncomputable def tauPath (ℓ : ℕ) (ω : ℕ → RootedTreeClass) : WithTop ℕ :=
  ⨅ t ∈ {t : ℕ | treeBall ℓ (ω t) = pathTreeClass ℓ}, (t : WithTop ℕ)
/-- Definitional expansion of `tauPath`. -/
theorem tauPath_def (ℓ : ℕ) (ω : ℕ → RootedTreeClass) :
    tauPath ℓ ω = ⨅ t ∈ {t : ℕ | treeBall ℓ (ω t) = pathTreeClass ℓ}, (t : WithTop ℕ) := by rfl
/-- `tauPath ℓ ω < ⊤` iff the trajectory visits the `ℓ`-ball `[Q_ℓ, ℓ]` at some finite time `t`. -/
@[simp, grind =] theorem tauPath_lt_top_iff {ℓ : ℕ} {ω : ℕ → RootedTreeClass} :
    tauPath ℓ ω < ⊤ ↔ ∃ t : ℕ, treeBall ℓ (ω t) = pathTreeClass ℓ := by
  simp only [tauPath, iInf_lt_iff, mem_ofPred_eq, exists_prop, WithTop.natCast_lt_top, and_true]
/-- `tauPath ℓ ω ≤ n` iff the trajectory hits `[Q_ℓ, ℓ]` at some time `t ≤ n`. -/
@[simp, grind =] theorem tauPath_le_iff {ℓ n : ℕ} {ω : ℕ → RootedTreeClass} :
    tauPath ℓ ω ≤ (n : WithTop ℕ) ↔ ∃ t ≤ n, treeBall ℓ (ω t) = pathTreeClass ℓ := by
  refine ⟨fun h ↦ ?_, fun ⟨t, htn, ht⟩ ↦ (iInf₂_le t ht).trans (Nat.cast_le.mpr htn)⟩
  have hlt : tauPath ℓ ω < ((n + 1 : ℕ) : WithTop ℕ) :=
    lt_of_le_of_lt h (Nat.cast_lt.mpr (Nat.lt_succ_self n))
  simp only [tauPath, iInf_lt_iff, mem_ofPred_eq, exists_prop, Nat.cast_lt] at hlt
  obtain ⟨t, ht, _⟩ := hlt; exact ⟨t, by omega, ht⟩
/-- `tauPath ℓ` is a stopping time for the canonical coordinate filtration `Filtration.piLE`. -/
theorem isStoppingTime_tauPath (ℓ : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ RootedTreeClass)) (tauPath ℓ) := by
  intro n; change MeasurableSet[Filtration.piLE n] {ω | tauPath ℓ ω ≤ (n : WithTop ℕ)}
  have heq : {ω : ℕ → RootedTreeClass | tauPath ℓ ω ≤ (n : WithTop ℕ)} =
      ⋃ t ∈ Finset.range (n + 1), {ω | ω t ∈ {x | treeBall ℓ x = pathTreeClass ℓ}} := by
    ext ω; simp only [mem_ofPred_eq, tauPath_le_iff, mem_iUnion, Finset.mem_range,
      Nat.lt_succ_iff, exists_prop]
  rw [heq]; exact Finset.measurableSet_biUnion (Finset.range (n + 1)) fun t ht ↦
    (measurableSet_setOf_treeBall_eq ℓ (pathTreeClass ℓ)).preimage ((Filtration.adapted_piLE t).mono
      (Filtration.piLE.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))) le_rfl)
/-- The event `{ω | tauPath ℓ ω ≤ n}` is measurable on `ℕ → RootedTreeClass`. -/
theorem measurableSet_tauPath_le (ℓ n : ℕ) :
    MeasurableSet {ω : ℕ → RootedTreeClass | tauPath ℓ ω ≤ (n : WithTop ℕ)} :=
  Filtration.piLE.le n _ (isStoppingTime_tauPath ℓ n)
/-- The event `{ω | tauPath ℓ ω < ⊤}` is measurable on `ℕ → RootedTreeClass`. -/
theorem measurableSet_tauPath_lt_top (ℓ : ℕ) :
    MeasurableSet {ω : ℕ → RootedTreeClass | tauPath ℓ ω < ⊤} := by
  have heq : {ω : ℕ → RootedTreeClass | tauPath ℓ ω < ⊤} =
      ⋃ n : ℕ, {ω | tauPath ℓ ω ≤ (n : WithTop ℕ)} := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, tauPath_lt_top_iff, tauPath_le_iff]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, t, le_rfl, ht⟩, fun ⟨_, t, _, ht⟩ ↦ ⟨t, ht⟩⟩
  rw [heq]; exact MeasurableSet.iUnion (measurableSet_tauPath_le ℓ)
/-- When `tauPath ℓ ω < ⊤`, it is attained at the minimum hitting time `t : ℕ`. -/
theorem tauPath_eq_natCast_of_lt_top {ℓ : ℕ} {ω : ℕ → RootedTreeClass} (h : tauPath ℓ ω < ⊤) :
    ∃ t : ℕ, tauPath ℓ ω = (t : WithTop ℕ) ∧ treeBall ℓ (ω t) = pathTreeClass ℓ ∧
      ∀ s < t, treeBall ℓ (ω s) ≠ pathTreeClass ℓ := by
  classical
  have hex := tauPath_lt_top_iff.mp h; let t := Nat.find hex
  have ht : treeBall ℓ (ω t) = pathTreeClass ℓ := Nat.find_spec hex
  exact ⟨t,
    le_antisymm (iInf₂_le t ht) (le_iInf₂ fun _ hs ↦ Nat.cast_le.mpr (Nat.find_min' hex hs)),
    ht, fun _ hs ↦ Nat.find_min hex hs⟩
/-- On `{tauPath ℓ < ⊤}`, the stopped state at `tauPath ℓ` has closed `ℓ`-ball `[Q_ℓ, ℓ]`. -/
theorem treeBall_stoppedValue_tauPath {ℓ : ℕ} {ω : ℕ → RootedTreeClass} (h : tauPath ℓ ω < ⊤) :
    treeBall ℓ (stoppedValue (fun t (x : ℕ → RootedTreeClass) ↦ x t) (tauPath ℓ) ω) =
      pathTreeClass ℓ := by
  obtain ⟨t, hτ, ht, -⟩ := tauPath_eq_natCast_of_lt_top h
  have hτ' : tauPath ℓ ω = WithTop.some t := hτ; rwa [MeasureTheory.stoppedValue_of_eq hτ']
/-- `p`-escapability of an initial measure `μ` on `RootedTreeClass`: for every `ℓ ≥ 1`,
`tauPath ℓ < ⊤` holds `treeBGRWLaw μ p`-almost surely. -/
@[expose] def IsPEscapable (p : ℝ) (μ : Measure RootedTreeClass) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᵐ ω ∂(treeBGRWLaw μ p), tauPath ℓ ω < ⊤
/-- Definitional expansion of `IsPEscapable`. -/
theorem isPEscapable_def (p : ℝ) (μ : Measure RootedTreeClass) :
    IsPEscapable p μ = ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᵐ ω ∂(treeBGRWLaw μ p), tauPath ℓ ω < ⊤ := rfl
/-- Characterization of `IsPEscapable`. -/
@[simp, grind =] theorem isPEscapable_iff {p : ℝ} {μ : Measure RootedTreeClass} :
    IsPEscapable p μ ↔ ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᵐ ω ∂(treeBGRWLaw μ p), tauPath ℓ ω < ⊤ := Iff.rfl

end Papers.arxiv_1709_10506
