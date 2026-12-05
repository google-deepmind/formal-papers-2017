module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitrofan M. Choban, Vasile Berinde, "A
   general concept of multiple fixed point for mappings defined on spaces with a distance",
   arXiv:1701.00517 (v1), https://arxiv.org/abs/1701.00517. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1701_00517.DistanceSpaces

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sequentiality, Separation, and Niemytzki–Nedev Neighborhoods (Section 2)

This module develops the topological and sequential results of Section 2 of Choban and Berinde
(`arXiv:1701.00517v1`) building on `Papers.arxiv_1701_00517.DistanceSpaces`:

1. **Sequentiality of distance topologies**: `DistanceConvergesTo.tendsto_semimetricTopology`,
   `isClosed_semimetricTopology_iff_distanceConvergesTo`, and
   `isClosed_semimetricTopology_iff_seq`.
2. **Remark 2.1**: proof that convergent sequences are Cauchy in $F$-symmetric spaces
   (`IsFSymmetric.isSemimetricCauchy_of_distanceConvergesTo`), together with concrete separating
   witnesses on `Option ℕ` (`nSymmSeqDist` and `quasiSeqDist`) showing this fails for
   $N$-symmetric spaces and quasimetric spaces.
3. **Remark 2.2 & hierarchy**: equivalence of `IsHDistance` with uniqueness of sequential limits
   (`isHDistance_iff_unique_limit`), plus `IsHDistance.isCDistance`,
   `IsNSymmetric.isCDistance`, and `IsFSymmetric.isCDistance`.
4. **Niemytzki–Nedev neighborhood theorem for $N$-distance spaces**: proof that open $d$-balls
   around $x$ belong to `nhds x` in `Metric.semimetricTopology d`, equivalence of topological and
   `d`-convergence, and equivalence of topological accumulation points of sequences with
   $d$-convergent subsequences (`IsNDistance.clusterPt_iff_exists_subseq`).

## Main declarations

- `DistanceConvergesTo.tendsto_semimetricTopology`,
  `isClosed_semimetricTopology_iff_distanceConvergesTo`, `isClosed_semimetricTopology_iff_seq`.
- `isHDistance_iff_unique_limit`, `IsHDistance.isCDistance`, `IsNSymmetric.isCDistance`,
  `IsFSymmetric.isCDistance`.
- `IsNDistance.forwardOpenBall_mem_nhds`, `IsNDistance.mem_nhds_iff`,
  `IsNDistance.tendsto_semimetricTopology_iff`, `IsNDistance.clusterPt_iff_exists_subseq`.
- `IsFSymmetric.isSemimetricCauchy_of_distanceConvergesTo`, `nSymmSeqDist`,
  `isNSymmetric_nSymmSeqDist`, `exists_isNSymmetric_convergesTo_not_cauchy`, `quasiSeqDist`,
  `isQuasimetric_quasiSeqDist`, `exists_isQuasimetric_convergesTo_not_cauchy`.

## Source correspondence

- `main.tex` (`arXiv:1701.00517v1`, Section 2):
  - Lines 207–211: `isClosed_semimetricTopology_iff_seq`.
  - Lines 258–260 (Remark 2.1):
    `IsFSymmetric.isSemimetricCauchy_of_distanceConvergesTo`,
    `exists_isNSymmetric_convergesTo_not_cauchy`, `exists_isQuasimetric_convergesTo_not_cauchy`.
  - Lines 272–274 (Remark 2.2): `isHDistance_iff_unique_limit`.

## Implementation notes

Remarks 2.1 and 2.2 and the Niemytzki–Nedev neighborhood results are formalized directly on
`Metric.semimetricTopology`.
-/

@[expose] public section

namespace Papers.arxiv_1701_00517

open Filter Set
open scoped Topology

section SequentialAndLimits

variable {X : Type*}

/-- Every $d$-convergent sequence converges topologically in `Metric.semimetricTopology d`. -/
theorem DistanceConvergesTo.tendsto_semimetricTopology {d : X → X → ℝ} {u : ℕ → X} {x : X}
    (hu : DistanceConvergesTo d u x) :
    Tendsto u atTop (@nhds X (Metric.semimetricTopology d) x) := by
  let _ : TopologicalSpace X := Metric.semimetricTopology d
  rw [distanceConvergesTo_iff, Metric.tendsto_nhds] at hu
  rw [tendsto_nhds]
  intro U hU hxU
  obtain ⟨r, hr, hrU⟩ := (Metric.isOpen_semimetricTopology_iff.mp hU) x hxU
  filter_upwards [hu r hr] with n hn
  apply hrU
  change d x (u n) < r
  rw [Real.dist_eq, sub_zero] at hn
  exact (le_abs_self _).trans_lt hn

/-- Every distance space `(X, Metric.semimetricTopology d)` is sequential: a subset $B$ is
closed iff it contains all $d$-limits of sequences in $B$. -/
theorem isClosed_semimetricTopology_iff_distanceConvergesTo {d : X → X → ℝ}
    (hd : IsDistance d) (B : Set X) :
    @IsClosed X (Metric.semimetricTopology d) B ↔
      ∀ (u : ℕ → X) (x : X), (∀ n, u n ∈ B) → DistanceConvergesTo d u x → x ∈ B := by
  let _ : TopologicalSpace X := Metric.semimetricTopology d
  constructor
  · intro hB u x hu hlim
    by_contra hx
    have hmem := hB.isOpen_compl.mem_nhds hx
    obtain ⟨n, hn⟩ := ((hlim.tendsto_semimetricTopology).eventually hmem).exists
    exact hn (hu n)
  · intro hseq
    rw [← isOpen_compl_iff, Metric.isOpen_semimetricTopology_iff]
    intro x hx
    by_contra! hno
    choose u hu_ball huB using fun n : ℕ ↦
      Set.not_subset.mp (hno (1 / ((n : ℝ) + 1)) (by positivity))
    have hlim : DistanceConvergesTo d u x := by
      rw [hd.convergesTo_iff_eps]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 : d x (u n) < 1 / ((n : ℝ) + 1) := hu_ball n
      have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      linarith
    exact hx (hseq u x (fun n ↦ by simpa using huB n) hlim)

/-- Every distance space `(X, Metric.semimetricTopology d)` is a sequential topological space:
a subset $B$ is closed iff it contains all topological limits of sequences in $B$. -/
theorem isClosed_semimetricTopology_iff_seq {d : X → X → ℝ} (hd : IsDistance d) (B : Set X) :
    @IsClosed X (Metric.semimetricTopology d) B ↔
      ∀ (u : ℕ → X) (x : X), (∀ n, u n ∈ B) →
        Tendsto u atTop (@nhds X (Metric.semimetricTopology d) x) → x ∈ B := by
  let _ : TopologicalSpace X := Metric.semimetricTopology d
  constructor
  · intro hB u x hu hlim
    by_contra hx
    obtain ⟨n, hn⟩ := (hlim.eventually (hB.isOpen_compl.mem_nhds hx)).exists
    exact hn (hu n)
  · intro hseq
    rw [isClosed_semimetricTopology_iff_distanceConvergesTo hd]
    exact fun u x hu hlim ↦ hseq u x hu hlim.tendsto_semimetricTopology

/-- Remark 2.2: a distance space $(X, d)$ is an $H$-distance space if and only if every convergent
sequence in $(X, d)$ has a unique limit. -/
theorem isHDistance_iff_unique_limit {d : X → X → ℝ} (hd : IsDistance d) :
    IsHDistance d ↔
      ∀ (u : ℕ → X) (x y : X),
        DistanceConvergesTo d u x → DistanceConvergesTo d u y → x = y := by
  constructor
  · intro hH u x y hux huy
    by_contra hne
    obtain ⟨δ, hδ, hdisj⟩ := hH.2 hne
    obtain ⟨N₁, hN₁⟩ := (hd.convergesTo_iff_eps.mp hux) δ hδ
    obtain ⟨N₂, hN₂⟩ := (hd.convergesTo_iff_eps.mp huy) δ hδ
    let N := max N₁ N₂
    have hxN : u N ∈ QuasiUniformity.forwardOpenBall d x δ := hN₁ N (le_max_left N₁ N₂)
    have hyN : u N ∈ QuasiUniformity.forwardOpenBall d y δ := hN₂ N (le_max_right N₁ N₂)
    exact (Set.disjoint_left.mp hdisj) hxN hyN
  · intro huniq
    refine ⟨hd, fun x y hxy ↦ ?_⟩
    by_contra! hmeet
    have hex : ∀ n : ℕ, ∃ z : X,
        z ∈ QuasiUniformity.forwardOpenBall d x (1 / ((n : ℝ) + 1)) ∩
          QuasiUniformity.forwardOpenBall d y (1 / ((n : ℝ) + 1)) := fun n ↦
      Set.not_disjoint_iff.mp (hmeet (1 / ((n : ℝ) + 1)) (by positivity))
    choose u hu using hex
    have hux : DistanceConvergesTo d u x := by
      rw [hd.convergesTo_iff_eps]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 : d x (u n) < 1 / ((n : ℝ) + 1) := (hu n).1
      have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      linarith
    have huy : DistanceConvergesTo d u y := by
      rw [hd.convergesTo_iff_eps]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 : d y (u n) < 1 / ((n : ℝ) + 1) := (hu n).2
      have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      linarith
    exact hxy (huniq u x y hux huy)

/-- Every $H$-distance space is a $C$-distance space. -/
theorem IsHDistance.isCDistance {d : X → X → ℝ} (hd : IsHDistance d) : IsCDistance d :=
  ⟨hd.isDistance, fun u x y _ ↦ (isHDistance_iff_unique_limit hd.isDistance).mp hd u x y⟩

/-- Every $N$-symmetric space is a $C$-distance space. -/
theorem IsNSymmetric.isCDistance {d : X → X → ℝ} (hd : IsNSymmetric d) : IsCDistance d :=
  hd.isHDistance.isCDistance

/-- Every $F$-symmetric space is a $C$-distance space. -/
theorem IsFSymmetric.isCDistance {d : X → X → ℝ} (hd : IsFSymmetric d) : IsCDistance d :=
  hd.isNSymmetric.isCDistance

/-- Remark 2.1 (positive half): in an $F$-symmetric space, every convergent sequence is Cauchy. -/
theorem IsFSymmetric.isSemimetricCauchy_of_distanceConvergesTo {d : X → X → ℝ}
    (hd : IsFSymmetric d) {u : ℕ → X} {x : X} (hu : DistanceConvergesTo d u x) :
    Metric.IsSemimetricCauchy d u := by
  rw [Metric.isSemimetricCauchy_iff]
  intro ε hε
  obtain ⟨δ, hδ, htri⟩ := hd.isFDistance.exists_le (half_pos hε)
  obtain ⟨N, hN⟩ := (hd.isSymmetric.isDistance.convergesTo_iff_eps.mp hu) δ hδ
  refine ⟨N, fun m n hm hn ↦ ?_⟩
  have hm' : d (u m) x ≤ δ := by rw [hd.isSymmetric.comm (u m) x]; exact (hN m hm).le
  have hn' : d x (u n) ≤ δ := (hN n hn).le
  exact (htri (u m) x (u n) hm' hn').trans_lt (half_lt_self hε)

end SequentialAndLimits

section NiemytzkiNedev

variable {X : Type*}

private def seqClosure (d : X → X → ℝ) (A : Set X) : Set X :=
  {y : X | ∀ r > 0, ∃ a ∈ A, d y a < r}

private theorem IsNDistance.isClosed_seqClosure {d : X → X → ℝ} (hd : IsNDistance d) (A : Set X) :
    @IsClosed X (Metric.semimetricTopology d) (seqClosure d A) := by
  let _ : TopologicalSpace X := Metric.semimetricTopology d
  rw [← isOpen_compl_iff, Metric.isOpen_semimetricTopology_iff]
  intro w hw
  simp only [Set.mem_compl_iff, seqClosure, Set.mem_ofPred_eq, not_forall, not_exists, not_and,
    not_lt] at hw
  obtain ⟨η, hη, hη_disj⟩ := hw
  obtain ⟨δ, hδ, htri⟩ := hd.exists_lt w hη
  refine ⟨δ, hδ, fun y hy hy_mem ↦ ?_⟩
  obtain ⟨a, haA, hya⟩ := hy_mem δ hδ
  have hwa : d w a < η := htri y a hy hya
  exact absurd hwa (not_lt.mpr (hη_disj a haA))

/-- Every open ball $B(x, d, r)$ ($r > 0$) in an $N$-distance space is a neighborhood of $x$ in
`Metric.semimetricTopology d`. -/
theorem IsNDistance.forwardOpenBall_mem_nhds {d : X → X → ℝ} (hd : IsNDistance d)
    (x : X) {r : ℝ} (hr : 0 < r) :
    QuasiUniformity.forwardOpenBall d x r ∈ @nhds X (Metric.semimetricTopology d) x := by
  let _ : TopologicalSpace X := Metric.semimetricTopology d
  let A : Set X := (QuasiUniformity.forwardOpenBall d x r)ᶜ
  let U : Set X := (seqClosure d A)ᶜ
  have hU_open : IsOpen U := isOpen_compl_iff.mpr (hd.isClosed_seqClosure A)
  have hxU : x ∈ U := by
    intro hx
    obtain ⟨a, haA, hxa⟩ := hx r hr
    exact haA hxa
  have hU_sub : U ⊆ QuasiUniformity.forwardOpenBall d x r := by
    intro y hyU
    by_contra hyA
    apply hyU
    intro ε hε
    exact ⟨y, hyA, by simpa [hd.isDistance.self y] using hε⟩
  exact Filter.mem_of_superset (hU_open.mem_nhds hxU) hU_sub

/-- Neighborhood characterization in `Metric.semimetricTopology d` for any $N$-distance space. -/
theorem IsNDistance.mem_nhds_iff {d : X → X → ℝ} (hd : IsNDistance d) {x : X} {s : Set X} :
    s ∈ @nhds X (Metric.semimetricTopology d) x ↔
      ∃ r > 0, QuasiUniformity.forwardOpenBall d x r ⊆ s := by
  let _ : TopologicalSpace X := Metric.semimetricTopology d
  constructor
  · intro hs
    obtain ⟨U, hUs, hUopen, hxU⟩ := _root_.mem_nhds_iff.mp hs
    obtain ⟨r, hr, hrU⟩ := (Metric.isOpen_semimetricTopology_iff.mp hUopen) x hxU
    exact ⟨r, hr, hrU.trans hUs⟩
  · rintro ⟨r, hr, hrs⟩
    exact Filter.mem_of_superset (hd.forwardOpenBall_mem_nhds x hr) hrs

/-- Filter convergence in `Metric.semimetricTopology d` for any $N$-distance space agrees with
$d(x, u_i) \to 0$. -/
theorem IsNDistance.tendsto_semimetricTopology_iff {ι : Type*} {l : Filter ι} {d : X → X → ℝ}
    (hd : IsNDistance d) {u : ι → X} {x : X} :
    Tendsto u l (@nhds X (Metric.semimetricTopology d) x) ↔
      Tendsto (fun i ↦ d x (u i)) l (nhds 0) := by
  let _ : TopologicalSpace X := Metric.semimetricTopology d
  constructor
  · intro h
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hmem := h (hd.forwardOpenBall_mem_nhds x hε)
    filter_upwards [hmem] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.isDistance.nonneg x (u i))]
    exact hi
  · intro h
    rw [Metric.tendsto_nhds] at h
    rw [tendsto_nhds]
    intro U hU hxU
    obtain ⟨r, hr, hrU⟩ := (Metric.isOpen_semimetricTopology_iff.mp hU) x hxU
    filter_upwards [h r hr] with i hi
    apply hrU
    change d x (u i) < r
    rw [Real.dist_eq, sub_zero] at hi
    exact (le_abs_self _).trans_lt hi

/-- In an $N$-distance space, $a \in X$ is a topological accumulation point of a sequence $u$ in
`Metric.semimetricTopology d` if and only if $u$ admits a subsequence converging to $a$ in $d$. -/
theorem IsNDistance.clusterPt_iff_exists_subseq {d : X → X → ℝ} (hd : IsNDistance d)
    {u : ℕ → X} {a : X} :
    @ClusterPt X (Metric.semimetricTopology d) a (Filter.map u atTop) ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ DistanceConvergesTo d (u ∘ φ) a := by
  let _ : TopologicalSpace X := Metric.semimetricTopology d
  constructor
  · intro hcl
    have hfreq : ∀ (k N : ℕ), ∃ n ≥ N, d a (u n) < 1 / ((k : ℝ) + 1) := by
      intro k N
      have hball : QuasiUniformity.forwardOpenBall d a (1 / ((k : ℝ) + 1)) ∈ 𝓝 a :=
        hd.forwardOpenBall_mem_nhds a (by positivity)
      have hIci : Set.Ici N ∈ atTop := Ici_mem_atTop N
      have hne : ((QuasiUniformity.forwardOpenBall d a (1 / ((k : ℝ) + 1))) ∩
          (u '' Set.Ici N)).Nonempty := by
        rw [ClusterPt] at hcl
        have hmem1 : QuasiUniformity.forwardOpenBall d a (1 / ((k : ℝ) + 1)) ∈
            𝓝 a ⊓ Filter.map u atTop :=
          Filter.mem_inf_of_left hball
        have hmem2 : u '' Set.Ici N ∈ 𝓝 a ⊓ Filter.map u atTop :=
          Filter.mem_inf_of_right (Filter.image_mem_map hIci)
        exact Filter.NeBot.nonempty_of_mem hcl (Filter.inter_mem hmem1 hmem2)
      obtain ⟨_, hball_mem, ⟨n, hnN, rfl⟩⟩ := hne
      exact ⟨n, hnN, hball_mem⟩
    let step : ℕ → ℕ := Nat.rec
      (hfreq 0 0).choose
      fun k prev ↦ (hfreq (k + 1) (prev + 1)).choose
    have hstep_mono : ∀ k, step k < step (k + 1) := fun k ↦
      Nat.lt_of_succ_le (hfreq (k + 1) (step k + 1)).choose_spec.1
    have hstep_dist : ∀ k, d a (u (step k)) < 1 / ((k : ℝ) + 1) := by
      intro k
      cases k with
      | zero => exact (hfreq 0 0).choose_spec.2
      | succ k => exact (hfreq (k + 1) (step k + 1)).choose_spec.2
    refine ⟨step, strictMono_nat_of_lt_succ hstep_mono, ?_⟩
    rw [hd.isDistance.convergesTo_iff_eps]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 : d a (u (step k)) < 1 / ((k : ℝ) + 1) := hstep_dist k
    have h2 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    dsimp only [Function.comp_apply]
    linarith
  · rintro ⟨φ, hφ, hlim⟩
    have htend : Tendsto (u ∘ φ) atTop (𝓝 a) := hlim.tendsto_semimetricTopology
    rw [clusterPt_iff_nonempty]
    intro U hU V hV
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (htend.eventually hU)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Filter.mem_map.mp hV)
    let k := max N₁ N₂
    exact ⟨u (φ k), hN₁ k (le_max_left N₁ N₂),
      hN₂ (φ k) ((le_max_right N₁ N₂).trans (hφ.id_le k))⟩

end NiemytzkiNedev

section Remark11Witnesses

/-- An $N$-symmetric distance on `Option ℕ` where `none` is the limit of `some n` at distance
$2^{-n}$, while distinct `some n`, `some m` have unit distance $1$. -/
noncomputable def nSymmSeqDist : Option ℕ → Option ℕ → ℝ
  | none, none => 0
  | none, some n => (1 / 2 : ℝ) ^ n
  | some n, none => (1 / 2 : ℝ) ^ n
  | some n, some m => if n = m then 0 else 1

lemma nSymmSeqDist_self (x : Option ℕ) : nSymmSeqDist x x = 0 := by
  cases x <;> simp [nSymmSeqDist]

lemma nSymmSeqDist_comm (x y : Option ℕ) : nSymmSeqDist x y = nSymmSeqDist y x := by
  cases x <;> cases y <;> simp [nSymmSeqDist, eq_comm]

lemma nSymmSeqDist_nonneg (x y : Option ℕ) : 0 ≤ nSymmSeqDist x y := by
  cases x <;> cases y <;> dsimp only [nSymmSeqDist]
  · exact le_refl 0
  · positivity
  · positivity
  · split_ifs <;> norm_num

lemma nSymmSeqDist_eq_zero_iff {x y : Option ℕ} : nSymmSeqDist x y = 0 ↔ x = y := by
  cases x <;> cases y <;> simp [nSymmSeqDist]

private lemma nSymmSeqDist_n_some_eq {n : ℕ} {w : Option ℕ}
    (hw : nSymmSeqDist (some n) w ≤ (1 / 2 : ℝ) ^ (n + 1)) : w = some n := by
  cases w with
  | none =>
    exfalso
    have hpow : (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ n := by
      rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
    change (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (n + 1) at hw
    linarith
  | some m =>
    by_cases hnm : n = m
    · rw [hnm]
    · exfalso
      have h1 : nSymmSeqDist (some n) (some m) = 1 := by simp [nSymmSeqDist, hnm]
      have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 :=
        calc (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
                (by norm_num : (1 / 2 : ℝ) ≤ 1) (by omega)
          _ = 1 / 2 := pow_one _
      linarith

/-- `nSymmSeqDist` is an $N$-symmetric distance on `Option ℕ`. -/
theorem isNSymmetric_nSymmSeqDist : IsNSymmetric nSymmSeqDist := by
  have hsym : IsSymmetric nSymmSeqDist :=
    isSymmetric_iff_isSemimetric.mpr (Metric.isSemimetric_iff.mpr
      ⟨nSymmSeqDist_nonneg, @nSymmSeqDist_eq_zero_iff, nSymmSeqDist_comm⟩)
  refine ⟨hsym, hsym.isDistance, fun x ε hε ↦ ?_⟩
  cases x with
  | none =>
    refine ⟨min ε (1 / 2), lt_min hε (by norm_num), fun y z hxy hyz ↦ ?_⟩
    cases y with
    | none => exact hyz.trans (min_le_left ε (1 / 2))
    | some n =>
      cases z with
      | none => rw [nSymmSeqDist_self]; exact hε.le
      | some m =>
        by_cases hnm : n = m
        · subst hnm; exact hxy.trans (min_le_left ε (1 / 2))
        · exfalso
          have h1 : nSymmSeqDist (some n) (some m) = 1 := by simp [nSymmSeqDist, hnm]
          linarith [hyz.trans (min_le_right ε (1 / 2))]
  | some n =>
    refine ⟨(1 / 2 : ℝ) ^ (n + 1), by positivity, fun y z hxy hyz ↦ ?_⟩
    obtain rfl := nSymmSeqDist_n_some_eq hxy
    obtain rfl := nSymmSeqDist_n_some_eq hyz
    rw [nSymmSeqDist_self]
    exact hε.le

/-- Remark 2.1 (negative witness for $N$-symmetric spaces): there exists an $N$-symmetric space
and a convergent sequence in it that is not Cauchy. -/
theorem exists_isNSymmetric_convergesTo_not_cauchy :
    ∃ (X : Type) (d : X → X → ℝ) (u : ℕ → X) (x : X),
      IsNSymmetric d ∧ DistanceConvergesTo d u x ∧ ¬ Metric.IsSemimetricCauchy d u := by
  refine ⟨Option ℕ, nSymmSeqDist, Option.some, none, isNSymmetric_nSymmSeqDist, ?_, ?_⟩
  · simp only [distanceConvergesTo_iff, nSymmSeqDist]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
  · intro hcauchy
    rw [Metric.isSemimetricCauchy_iff] at hcauchy
    obtain ⟨N, hN⟩ := hcauchy (1 / 2) (by norm_num)
    have hlt := hN le_rfl (Nat.le_succ N)
    simp [nSymmSeqDist] at hlt
    linarith

/-- A quasimetric on `Option ℕ` where `none` is the limit of `some n` from the left at distance
$2^{-n}$, while reverse distances and distances between distinct `some n`, `some m` equal $1$. -/
noncomputable def quasiSeqDist : Option ℕ → Option ℕ → ℝ
  | none, none => 0
  | none, some n => (1 / 2 : ℝ) ^ n
  | some _, none => 1
  | some n, some m => if n = m then 0 else 1

lemma quasiSeqDist_nonneg (x y : Option ℕ) : 0 ≤ quasiSeqDist x y := by
  cases x <;> cases y <;> dsimp only [quasiSeqDist]
  · exact le_refl 0
  · positivity
  · exact zero_le_one
  · split_ifs <;> norm_num

/-- `quasiSeqDist` is a quasimetric on `Option ℕ`. -/
theorem isQuasimetric_quasiSeqDist : IsQuasimetric quasiSeqDist := by
  refine ⟨⟨quasiSeqDist_nonneg, fun x y ↦ ?_⟩, fun x y z ↦ ?_⟩
  · cases x with
    | none =>
      cases y with
      | none => simp [quasiSeqDist]
      | some k =>
        change (1 / 2 : ℝ) ^ k + 1 = 0 ↔ none = some k
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
        simp only [reduceCtorEq, iff_false]
        linarith
    | some n =>
      cases y with
      | none =>
        change 1 + (1 / 2 : ℝ) ^ n = 0 ↔ some n = none
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
        simp only [reduceCtorEq, iff_false]
        linarith
      | some m =>
        by_cases hnm : n = m
        · subst hnm; simp [quasiSeqDist]
        · simp [quasiSeqDist, hnm, Ne.symm hnm]
  · have hpow_le : ∀ n : ℕ, (1 / 2 : ℝ) ^ n ≤ 1 := fun n ↦
      pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    cases x with
    | none =>
      cases z with
      | none =>
        change (0 : ℝ) ≤ quasiSeqDist none y + quasiSeqDist y none
        linarith [quasiSeqDist_nonneg none y, quasiSeqDist_nonneg y none]
      | some m =>
        cases y with
        | none => simp [quasiSeqDist]
        | some k =>
          by_cases hkm : k = m
          · subst hkm; simp [quasiSeqDist]
          · simp only [quasiSeqDist, hkm, ↓reduceIte]
            have hm : (1 / 2 : ℝ) ^ m ≤ 1 := hpow_le m
            have hk : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
            linarith
    | some n =>
      cases z with
      | none =>
        cases y with
        | none => simp [quasiSeqDist]
        | some k =>
          by_cases hnk : n = k
          · subst hnk; simp [quasiSeqDist]
          · simp [quasiSeqDist, hnk]
      | some m =>
        by_cases hnm : n = m
        · subst hnm
          change (if n = n then (0 : ℝ) else 1) ≤
            quasiSeqDist (some n) y + quasiSeqDist y (some n)
          simp only [↓reduceIte]
          linarith [quasiSeqDist_nonneg (some n) y, quasiSeqDist_nonneg y (some n)]
        · cases y with
          | none =>
            simp only [quasiSeqDist, hnm, ↓reduceIte]
            have hm : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
            linarith
          | some k =>
            by_cases hnk : n = k
            · subst hnk; simp [quasiSeqDist, hnm]
            · by_cases hkm : k = m
              · subst hkm; simp [quasiSeqDist, hnm]
              · simp [quasiSeqDist, hnm, hnk, hkm]

/-- Remark 2.1 (negative witness for quasimetric spaces): there exists a quasimetric space and a
convergent sequence in it that is not Cauchy. -/
theorem exists_isQuasimetric_convergesTo_not_cauchy :
    ∃ (X : Type) (d : X → X → ℝ) (u : ℕ → X) (x : X),
      IsQuasimetric d ∧ DistanceConvergesTo d u x ∧ ¬ Metric.IsSemimetricCauchy d u := by
  refine ⟨Option ℕ, quasiSeqDist, Option.some, none, isQuasimetric_quasiSeqDist, ?_, ?_⟩
  · simp only [distanceConvergesTo_iff, quasiSeqDist]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
  · intro hcauchy
    rw [Metric.isSemimetricCauchy_iff] at hcauchy
    obtain ⟨N, hN⟩ := hcauchy (1 / 2) (by norm_num)
    have hlt := hN le_rfl (Nat.le_succ N)
    simp [quasiSeqDist] at hlt
    linarith

end Remark11Witnesses

end Papers.arxiv_1701_00517
