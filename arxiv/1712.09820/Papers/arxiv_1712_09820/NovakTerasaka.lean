module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagarmoy Bag, Sudip Kumar Acharyya, Pritam
   Rooj, Goutam Bhunia, "Some new results on functions in $C(X)$ having their support on ideals
   of closed sets", arXiv:1712.09820v1, https://arxiv.org/abs/1712.09820. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactification.Realcompact
public import PaperLib.Topology.Separation.PSpace

import PaperLib.Topology.Compactness.LimitPointCompact
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Topology.Compactification.StoneCech

/-!
# Construction under Standard Lean Axioms of a Novák–Terasaka Pair of Countably Compact Tychonoff
Spaces

This module constructs under standard Lean axioms a pair of Tychonoff (`T35Space`), countably
compact (`CountablyCompactSpace`) subspaces $M, N \subseteq \beta\mathbb{N}$ whose product
$M \times N$ fails to be pseudocompact (`¬ TopologicalSpace.IsPseudocompact (M × N)`), and deduces
the existence of a countable family $(X_k)_{k \in \mathbb{N}}$ of countably compact Tychonoff
(hence pseudocompact) spaces whose product $\prod_{k \in \mathbb{N}} X_k$ is not pseudocompact.

## Proof overview

1. **Cardinality of $\beta\mathbb{N}$ (`mk_ultrafilter_nat`)**: Using Hausdorff's independent
   family on the countable index type `IndepIndex` of finite pairs $(F, \mathcal{A})$ with
   $\mathcal{A} \subseteq \mathcal{P}(F)$, we construct an injection $(2^{\mathbb{N}} \to
   \mathrm{Bool}) \hookrightarrow \mathrm{Ultrafilter}(\mathbb{N})$ and match the upper bound
   via the power-set embedding, yielding $\#(\beta\mathbb{N}) = 2^{2^{\aleph_0}}$.
2. **Closure cardinality (`mk_closure_eq_kappa`)**: Every infinite subset $S \subseteq
   \beta\mathbb{N}$ contains a discrete sequence separated by pairwise disjoint basic clopen sets,
   inducing an injection $\beta\mathbb{N} \hookrightarrow \overline{S}$ via ultrafilter limits
   (`Ultrafilter.bind`), so $\#\overline{S} = 2^{2^{\aleph_0}}$.
3. **Transfinite recursion (`stagePair`, `novakLeft`, `novakRight`)**: Enumerating
   $\mathrm{Bool} \times \beta\mathbb{N}^{\mathbb{N}}$ by the initial ordinal of $2^{2^{\aleph_0}}$,
   we recursively choose disjoint points outside $\mathbb{N}$ in the closures of infinite
   sequences, guaranteeing `LimitPointCompactSpace` (hence `CountablyCompactSpace`) for both $M$
   and $N$ while keeping $M \cap N = \mathbb{N}$.
4. **Failure of product pseudocompactness (`not_isPseudocompact_novakProd`)**: The diagonal
   $\{(n, n) : n \in \mathbb{N}\}$ is clopen and discrete in $M \times N$, supporting an unbounded
   continuous real-valued function.

## Main declarations

- `Papers.arxiv_1712_09820.exists_novakTerasaka_pair`: existence under standard Lean axioms of
  Tychonoff countably compact spaces $M, N$ whose product $M \times N$ is not pseudocompact.
- `Papers.arxiv_1712_09820.exists_t35_countablyCompact_not_isPseudocompact_pi`: existence under
  standard Lean axioms of a sequence $(X_k)_{k \in \mathbb{N}}$ of Tychonoff countably compact
  (and pseudocompact) spaces whose product $\prod_{k \in \mathbb{N}} X_k$ is not pseudocompact.

## Source correspondence

- `main.tex` (`arXiv:1712.09820v1`), Section 3 (counterexample disproving the converses of
  Theorems 3.6 and 3.7; see `README.md`).
-/

public section

namespace Papers.arxiv_1712_09820

open Cardinal Filter Ordinal Set Topology

section UltrafilterNatCardinality

private abbrev BetaNat : Type := Ultrafilter ℕ

private noncomputable def kappa : Cardinal.{0} :=
  (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ Cardinal.aleph0)

private lemma aleph0_lt_kappa : Cardinal.aleph0 < kappa := by
  have h1 : Cardinal.aleph0 < (2 : Cardinal.{0}) ^ Cardinal.aleph0 :=
    Cardinal.cantor Cardinal.aleph0
  have h2 : (2 : Cardinal.{0}) ^ Cardinal.aleph0 < kappa :=
    Cardinal.cantor ((2 : Cardinal.{0}) ^ Cardinal.aleph0)
  exact h1.trans h2

private abbrev IndepIndex : Type :=
  {q : Finset ℕ × Finset (Finset ℕ) // ∀ A ∈ q.2, A ⊆ q.1}

private lemma mk_indepIndex : #IndepIndex = Cardinal.aleph0 := by
  have hinf : Infinite IndepIndex :=
    Infinite.of_injective (fun n : ℕ ↦ (⟨({n}, ∅), by simp⟩ : IndepIndex)) fun m n hmn ↦ by
      have h1 : ({m} : Finset ℕ) = {n} := congrArg (fun x ↦ x.1.1) hmn
      exact Finset.singleton_injective h1
  exact Cardinal.mk_eq_aleph0 IndepIndex

private def indepSet (S : Set ℕ) : Set IndepIndex :=
  {q : IndepIndex | ∃ A ∈ q.1.2, (A : Set ℕ) = S ∩ (q.1.1 : Set ℕ)}

private lemma hausdorff_indep_family (F G : Finset (Set ℕ)) (hdisj : Disjoint F G) :
    ∃ q : IndepIndex, (∀ S ∈ F, q ∈ indepSet S) ∧ (∀ T ∈ G, q ∉ indepSet T) := by
  classical
  have hne : ∀ p : Set ℕ × Set ℕ, p ∈ F ×ˢ G → ∃ n : ℕ, (n ∈ p.1 ↔ n ∉ p.2) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hpF, hpG⟩
    have hST : p.1 ≠ p.2 := fun h ↦ Finset.disjoint_left.mp hdisj hpF (h ▸ hpG)
    by_contra! hall
    apply hST
    ext n
    rcases hall n with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact iff_of_true h1 h2
    · exact iff_of_false h1 h2
  choose witness hwitness using fun p : {p : Set ℕ × Set ℕ // p ∈ F ×ˢ G} ↦ hne p.1 p.2
  let F₀ : Finset ℕ := (F ×ˢ G).attach.image witness
  let q : IndepIndex := ⟨(F₀, F.image fun S ↦ F₀.filter (· ∈ S)), by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨S, _, rfl⟩
    exact Finset.filter_subset _ F₀⟩
  refine ⟨q, ?_, ?_⟩
  · intro S hSF
    refine ⟨F₀.filter (· ∈ S), Finset.mem_image.mpr ⟨S, hSF, rfl⟩, ?_⟩
    ext n
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_inter_iff]
    exact and_comm
  · intro T hTG ⟨A, hA, hAT⟩
    rcases Finset.mem_image.mp hA with ⟨S, hSF, rfl⟩
    have hpMem : (S, T) ∈ F ×ˢ G := Finset.mem_product.mpr ⟨hSF, hTG⟩
    let w := witness ⟨(S, T), hpMem⟩
    have hwF₀ : w ∈ F₀ :=
      Finset.mem_image.mpr ⟨⟨(S, T), hpMem⟩, Finset.mem_attach _ _, rfl⟩
    have hwEq : w ∈ ((F₀.filter (· ∈ S) : Finset ℕ) : Set ℕ) ↔ w ∈ T ∩ (F₀ : Set ℕ) := by
      rw [hAT]
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, hwF₀, true_and,
      Set.mem_inter_iff, and_true] at hwEq
    have hiff : w ∈ S ↔ w ∉ T := hwitness ⟨(S, T), hpMem⟩
    by_cases hwS : w ∈ S
    · exact hiff.mp hwS (hwEq.mp hwS)
    · have hwT : w ∈ T := Classical.byContradiction fun h ↦ hwS (hiff.mpr h)
      exact hwS (hwEq.mpr hwT)

private lemma mk_ultrafilter_nat : #BetaNat = kappa := by
  apply le_antisymm
  · have hinj : Function.Injective (fun u : BetaNat ↦ {s : Set ℕ | s ∈ u}) := by
      intro u v huv
      ext s
      exact Set.ext_iff.mp huv s
    calc #BetaNat ≤ #(Set (Set ℕ)) := Cardinal.mk_le_of_injective hinj
      _ = kappa := by simp [kappa]
  · obtain ⟨e⟩ : Nonempty (IndepIndex ≃ ℕ) :=
      Cardinal.eq.mp (mk_indepIndex.trans (Cardinal.mk_nat).symm)
    have hBase : ∀ ε : Set ℕ → Bool, ∃ u : Ultrafilter IndepIndex,
        ∀ S : Set ℕ, (if ε S = true then indepSet S else (indepSet S)ᶜ) ∈ u := by
      intro ε
      let B : Set ℕ → Set IndepIndex := fun S ↦ if ε S = true then indepSet S else (indepSet S)ᶜ
      let ℱ : Filter IndepIndex := ⨅ I : Finset (Set ℕ), 𝓟 (⋂ S ∈ I, B S)
      have hneBot : NeBot ℱ := by
        refine Filter.iInf_neBot_of_directed' ?_ fun I ↦ Filter.principal_neBot_iff.mpr ?_
        · intro I₁ I₂
          refine ⟨I₁ ∪ I₂, principal_mono.mpr ?_, principal_mono.mpr ?_⟩
          · intro q hq
            simp only [Set.mem_iInter, Finset.mem_union] at hq ⊢
            exact fun S hS ↦ hq S (Or.inl hS)
          · intro q hq
            simp only [Set.mem_iInter, Finset.mem_union] at hq ⊢
            exact fun S hS ↦ hq S (Or.inr hS)
        · classical
          let F := I.filter fun S ↦ ε S = true
          let G := I.filter fun S ↦ ε S ≠ true
          have hdisj : Disjoint F G := Finset.disjoint_left.mpr fun S hF hG ↦
            (Finset.mem_filter.mp hG).2 (Finset.mem_filter.mp hF).2
          obtain ⟨q, hqF, hqG⟩ := hausdorff_indep_family F G hdisj
          refine ⟨q, Set.mem_iInter₂.mpr fun S hSI ↦ ?_⟩
          by_cases hε : ε S = true
          · simp only [B, hε]
            exact hqF S (Finset.mem_filter.mpr ⟨hSI, hε⟩)
          · simp only [B, hε]
            exact hqG S (Finset.mem_filter.mpr ⟨hSI, hε⟩)
      obtain ⟨u, hu⟩ := Ultrafilter.exists_le ℱ
      refine ⟨u, fun S ↦ hu ?_⟩
      exact Filter.mem_iInf_of_mem {S} (Filter.mem_principal.mpr (by simp [B]))
    choose choiceUf hchoiceUf using hBase
    have hinj : Function.Injective (fun ε : Set ℕ → Bool ↦ (choiceUf ε).map e) := by
      intro ε₁ ε₂ hε
      have hmap : Filter.map e (choiceUf ε₁ : Filter IndepIndex) =
          Filter.map e (choiceUf ε₂ : Filter IndepIndex) := congrArg Ultrafilter.toFilter hε
      have hu : choiceUf ε₁ = choiceUf ε₂ :=
        Ultrafilter.coe_injective (Filter.map_injective e.injective hmap)
      ext S
      have h1 := hchoiceUf ε₁ S
      have h2 : (if ε₂ S = true then indepSet S else (indepSet S)ᶜ) ∈ choiceUf ε₁ :=
        hu ▸ hchoiceUf ε₂ S
      have hne : ((if ε₁ S = true then indepSet S else (indepSet S)ᶜ) ∩
          (if ε₂ S = true then indepSet S else (indepSet S)ᶜ)).Nonempty :=
        Filter.nonempty_of_mem (Filter.inter_mem h1 h2)
      cases hb₁ : ε₁ S <;> cases hb₂ : ε₂ S
      · rfl
      · simp [hb₁, hb₂] at hne
      · simp [hb₁, hb₂] at hne
      · rfl
    calc kappa = #(Set ℕ → Bool) := by simp [kappa]
      _ ≤ #BetaNat := Cardinal.mk_le_of_injective hinj

end UltrafilterNatCardinality

section ClosureCardinality

private lemma exists_clopen_split_of_infinite {T : Set BetaNat} (hT : T.Infinite) :
    ∃ (x : BetaNat) (V : Set ℕ), x ∈ T ∧ V ∈ x ∧ (T \ {w : BetaNat | V ∈ w}).Infinite := by
  obtain ⟨x, hxT⟩ := hT.nonempty
  obtain ⟨y, hyT, hyx⟩ := (hT.sdiff (Set.finite_singleton x)).nonempty
  have hne : x ≠ y := Ne.symm hyx
  have hexV : ∃ V : Set ℕ, V ∈ x ∧ V ∉ y := by
    by_contra! hall
    apply hne
    ext V
    refine ⟨hall V, fun hVy ↦ ?_⟩
    by_contra hVx
    have hVc : Vᶜ ∈ x := Ultrafilter.compl_mem_iff_notMem.mpr hVx
    exact y.empty_notMem (by simpa using Filter.inter_mem (hall Vᶜ hVc) hVy)
  obtain ⟨V, hVx, hVy⟩ := hexV
  have hsub : T ⊆ (T \ {w : BetaNat | V ∈ w}) ∪ (T \ {w : BetaNat | Vᶜ ∈ w}) := by
    intro w hw
    by_cases hwV : V ∈ w
    · refine Or.inr ⟨hw, fun hwVc ↦ ?_⟩
      exact w.empty_notMem (by simpa using Filter.inter_mem hwV hwVc)
    · exact Or.inl ⟨hw, hwV⟩
  by_cases h1 : (T \ {w : BetaNat | V ∈ w}).Infinite
  · exact ⟨x, V, hxT, hVx, h1⟩
  · have h2 : (T \ {w : BetaNat | Vᶜ ∈ w}).Infinite := by
      by_contra h2
      exact hT (((Set.not_infinite.mp h1).union (Set.not_infinite.mp h2)).subset hsub)
    exact ⟨y, Vᶜ, hyT, Ultrafilter.compl_mem_iff_notMem.mpr hVy, h2⟩

private lemma mk_closure_eq_kappa {S : Set BetaNat} (hS : S.Infinite) :
    #↑(closure S) = kappa := by
  apply le_antisymm
  · calc #↑(closure S) ≤ #BetaNat := Cardinal.mk_subtype_le _
      _ = kappa := mk_ultrafilter_nat
  · let State := {T : Set BetaNat // T.Infinite}
    let step : State → Σ (p : BetaNat × Set ℕ), State := fun T ↦
      let h := exists_clopen_split_of_infinite T.2
      ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h)),
        ⟨T.1 \ {w : BetaNat | Classical.choose (Classical.choose_spec h) ∈ w},
          (Classical.choose_spec (Classical.choose_spec h)).2.2⟩⟩
    let seq : ℕ → State := Nat.rec ⟨S, hS⟩ fun _ T ↦ (step T).2
    let x : ℕ → BetaNat := fun n ↦ (step (seq n)).1.1
    let V₀ : ℕ → Set ℕ := fun n ↦ (step (seq n)).1.2
    have hseq_sub : ∀ m n : ℕ, m ≤ n → (seq n).1 ⊆ (seq m).1 := by
      intro m n hmn
      induction hmn with
      | refl => exact subset_rfl
      | @step k _ ih => exact Set.sdiff_subset.trans ih
    have hx_mem_seq : ∀ n : ℕ, x n ∈ (seq n).1 := fun n ↦
      (Classical.choose_spec (Classical.choose_spec (exists_clopen_split_of_infinite (seq n).2))).1
    have hV₀_mem : ∀ n : ℕ, V₀ n ∈ x n := fun n ↦
      (Classical.choose_spec
        (Classical.choose_spec (exists_clopen_split_of_infinite (seq n).2))).2.1
    have hxS : ∀ n : ℕ, x n ∈ S := fun n ↦ hseq_sub 0 n (Nat.zero_le n) (hx_mem_seq n)
    have hV₀_notMem : ∀ ⦃k n : ℕ⦄, k < n → V₀ k ∉ x n := by
      intro k n hkn
      have hsub : (seq n).1 ⊆ (seq (k + 1)).1 := hseq_sub (k + 1) n hkn
      exact (hsub (hx_mem_seq n)).2
    let V : ℕ → Set ℕ := fun n ↦ V₀ n \ ⋃ k ∈ Finset.range n, V₀ k
    have hVx : ∀ n : ℕ, V n ∈ x n := by
      intro n
      have hcompl : (⋃ k ∈ Finset.range n, V₀ k)ᶜ ∈ x n := by
        rw [Set.compl_iUnion₂]
        refine (Filter.biInter_finset_mem (Finset.range n)).mpr fun k hk ↦ ?_
        exact Ultrafilter.compl_mem_iff_notMem.mpr (hV₀_notMem (Finset.mem_range.mp hk))
      exact Filter.inter_mem (hV₀_mem n) hcompl
    have hVdisj : ∀ ⦃m n : ℕ⦄, m ≠ n → Disjoint (V m) (V n) := by
      suffices hlt : ∀ ⦃m n : ℕ⦄, m < n → Disjoint (V m) (V n) by
        intro m n hmn
        rcases lt_trichotomy m n with h | rfl | h
        · exact hlt h
        · exact False.elim (hmn rfl)
        · exact (hlt h).symm
      intro m n hmn
      rw [Set.disjoint_left]
      intro a ham han
      apply han.2
      exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hmn, ham.1⟩
    let Φ : BetaNat → BetaNat := fun 𝒰 ↦ 𝒰.bind x
    have hΦ_mem : ∀ 𝒰 : BetaNat, Φ 𝒰 ∈ closure S := by
      intro 𝒰
      rw [mem_closure_iff_nhds]
      intro W hW
      obtain ⟨B, ⟨s, rfl⟩, hsΦ, hBW⟩ := ultrafilterBasis_is_basis.mem_nhds_iff.mp hW
      have hs_mem : {n : ℕ | s ∈ x n} ∈ 𝒰 := hsΦ
      obtain ⟨n, hn⟩ := Filter.nonempty_of_mem hs_mem
      exact ⟨x n, hBW hn, hxS n⟩
    have hΦ_inj : Function.Injective Φ := by
      intro 𝒰₁ 𝒰₂ hΦeq
      ext E
      suffices h : ∀ 𝒰 𝒰' : BetaNat, Φ 𝒰 = Φ 𝒰' → E ∈ 𝒰 → E ∈ 𝒰' from
        ⟨h 𝒰₁ 𝒰₂ hΦeq, h 𝒰₂ 𝒰₁ hΦeq.symm⟩
      intro 𝒰 𝒰' heq hE
      let s : Set ℕ := ⋃ n ∈ E, V n
      have hs1 : s ∈ Φ 𝒰 := by
        change {n : ℕ | s ∈ x n} ∈ 𝒰
        refine Filter.mem_of_superset hE fun n hnE ↦ ?_
        exact Filter.mem_of_superset (hVx n) (Set.subset_biUnion_of_mem hnE)
      have hs2 : {n : ℕ | s ∈ x n} ∈ 𝒰' := by
        change s ∈ Φ 𝒰'
        rwa [← heq]
      refine Filter.mem_of_superset hs2 fun m hm ↦ ?_
      obtain ⟨k, hkm, hks⟩ := Filter.nonempty_of_mem (Filter.inter_mem (hVx m) hm)
      obtain ⟨n, hnE, hkn⟩ := Set.mem_iUnion₂.mp hks
      by_cases hmn : m = n
      · exact hmn ▸ hnE
      · exact absurd hkn (Set.disjoint_left.mp (hVdisj hmn) hkm)
    let Φ' : BetaNat → ↑(closure S) := fun 𝒰 ↦ ⟨Φ 𝒰, hΦ_mem 𝒰⟩
    have hΦ'_inj : Function.Injective Φ' := fun 𝒰₁ 𝒰₂ h ↦ hΦ_inj (congrArg Subtype.val h)
    calc kappa = #BetaNat := mk_ultrafilter_nat.symm
      _ ≤ #↑(closure S) := Cardinal.mk_le_of_injective hΦ'_inj

end ClosureCardinality

section TransfiniteConstruction

private lemma mk_task : #(Bool × (ℕ → BetaNat)) = kappa := by
  have h2_le_aleph0 : (2 : Cardinal.{0}) ≤ Cardinal.aleph0 := by norm_num
  have h2_le_kappa : (2 : Cardinal.{0}) ≤ kappa := h2_le_aleph0.trans aleph0_lt_kappa.le
  have hpow_c : ((2 : Cardinal.{0}) ^ Cardinal.aleph0) * Cardinal.aleph0 =
      (2 : Cardinal.{0}) ^ Cardinal.aleph0 :=
    Cardinal.mul_eq_left (Cardinal.cantor Cardinal.aleph0).le
      (Cardinal.cantor Cardinal.aleph0).le Cardinal.aleph0_ne_zero
  have hpow : kappa ^ Cardinal.aleph0 = kappa := by
    simp only [kappa, ← Cardinal.power_mul, hpow_c]
  calc #(Bool × (ℕ → BetaNat)) = (2 : Cardinal.{0}) * (#BetaNat ^ #ℕ) := by simp
    _ = (2 : Cardinal.{0}) * (kappa ^ Cardinal.aleph0) := by
        rw [mk_ultrafilter_nat, Cardinal.mk_nat]
    _ = (2 : Cardinal.{0}) * kappa := by rw [hpow]
    _ = kappa := Cardinal.mul_eq_right aleph0_lt_kappa.le h2_le_kappa (by norm_num)

private noncomputable def taskEquiv : kappa.ord.ToType ≃ Bool × (ℕ → BetaNat) :=
  Classical.choice (Cardinal.eq.mp
    ((Cardinal.mk_toType kappa.ord).trans ((Cardinal.card_ord kappa).trans mk_task.symm)))

private noncomputable def forbiddenBefore (i : kappa.ord.ToType)
    (prev : ∀ j < i, BetaNat × BetaNat) : Set BetaNat :=
  Set.range (pure : ℕ → BetaNat) ∪
    (⋃ j : {j : kappa.ord.ToType // j < i}, {(prev j.1 j.2).1, (prev j.1 j.2).2}) ∪
    Set.range (taskEquiv i).2

private lemma mk_forbiddenBefore_lt_kappa (i : kappa.ord.ToType)
    (prev : ∀ j < i, BetaNat × BetaNat) : #(forbiddenBefore i prev) < kappa := by
  let pureSet : Set BetaNat := Set.range (pure : ℕ → BetaNat)
  let seqSet : Set BetaNat := Set.range (taskEquiv i).2
  have hpure : #pureSet < kappa :=
    (Cardinal.mk_range_le.trans (by simp)).trans_lt aleph0_lt_kappa
  have hseq : #seqSet < kappa :=
    (Cardinal.mk_range_le.trans (by simp)).trans_lt aleph0_lt_kappa
  have hi_lt : (i.toOrd : Ordinal.{0}) < kappa.ord := i.toOrd.2
  have hi_card : (i.toOrd : Ordinal.{0}).card < kappa :=
    Cardinal.lt_ord.mp hi_lt
  have hsub_inj : Function.Injective
      (fun j : {j : kappa.ord.ToType // j < i} ↦
        (Ordinal.ToType.mk (o := (i.toOrd : Ordinal.{0})))
          ⟨(j.1.toOrd : Ordinal.{0}), Ordinal.ToType.mk.symm.lt_iff_lt.mpr j.2⟩) := by
    intro j₁ j₂ hj
    have hord : (j₁.1.toOrd : Ordinal.{0}) = (j₂.1.toOrd : Ordinal.{0}) :=
      congrArg (fun x : Set.Iio (i.toOrd : Ordinal.{0}) ↦ x.1)
        ((OrderIso.injective (Ordinal.ToType.mk (o := (i.toOrd : Ordinal.{0})))) hj)
    exact Subtype.ext ((OrderIso.injective Ordinal.ToType.mk.symm) (Subtype.ext hord))
  have hidx_lt : #{j : kappa.ord.ToType // j < i} < kappa :=
    ((Cardinal.mk_le_of_injective hsub_inj).trans (Cardinal.mk_toType _).le).trans_lt hi_card
  let pairSet : Set BetaNat :=
    ⋃ j : {j : kappa.ord.ToType // j < i}, ({(prev j.1 j.2).1, (prev j.1 j.2).2} : Set BetaNat)
  have hunion : #pairSet < kappa := by
    have hle : #pairSet ≤ #{j : kappa.ord.ToType // j < i} * 2 := by
      refine (Cardinal.mk_iUnion_le _).trans
        (mul_le_mul_of_nonneg_left (ciSup_le' fun j ↦ Cardinal.mk_insert_le.trans (by norm_num))
          zero_le)
    have hmul_lt : #{j : kappa.ord.ToType // j < i} * 2 < kappa := by
      rcases lt_or_ge #{j : kappa.ord.ToType // j < i} Cardinal.aleph0 with hfin | hinf
      · exact (Cardinal.mul_lt_aleph0 hfin (by norm_num)).trans aleph0_lt_kappa
      · rw [Cardinal.mul_eq_left hinf
          ((by norm_num : (2 : Cardinal.{0}) ≤ Cardinal.aleph0).trans hinf) (by norm_num)]
        exact hidx_lt
    exact hle.trans_lt hmul_lt
  let leftUnion : Set BetaNat := pureSet ∪ pairSet
  have h1 : #leftUnion < kappa :=
    (@Cardinal.mk_union_le BetaNat pureSet pairSet).trans_lt
      (Cardinal.add_lt_of_lt aleph0_lt_kappa.le hpure hunion)
  exact (@Cardinal.mk_union_le BetaNat leftUnion seqSet).trans_lt
    (Cardinal.add_lt_of_lt aleph0_lt_kappa.le h1 hseq)

private lemma exists_notMem_of_mk_lt_kappa {F : Set BetaNat} (hF : #F < kappa) :
    (Set.univ \ F).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
  have hle : kappa ≤ #F := by
    calc kappa = #BetaNat := mk_ultrafilter_nat.symm
      _ = #(Set.univ : Set BetaNat) := (Cardinal.mk_univ).symm
      _ ≤ #F := Cardinal.mk_le_mk_of_subset h
  exact not_lt_of_ge hle hF

private lemma exists_mem_closure_diff_of_infinite {S F : Set BetaNat} (hS : S.Infinite)
    (hF : #F < kappa) : (closure S \ F).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
  have hle : kappa ≤ #F := by
    calc kappa = #↑(closure S) := (mk_closure_eq_kappa hS).symm
      _ ≤ #F := Cardinal.mk_le_mk_of_subset h
  exact not_lt_of_ge hle hF

private lemma mk_union_singleton_lt_kappa {F : Set BetaNat} (hF : #F < kappa) (x : BetaNat) :
    #((F ∪ ({x} : Set BetaNat) : Set BetaNat)) < kappa := by
  let Sx : Set BetaNat := {x}
  have hx : #Sx < kappa :=
    (Cardinal.mk_singleton x).trans_lt ((by norm_num : (1 : Cardinal.{0}) < Cardinal.aleph0).trans
      aleph0_lt_kappa)
  exact (@Cardinal.mk_union_le BetaNat F Sx).trans_lt
    (Cardinal.add_lt_of_lt aleph0_lt_kappa.le hF hx)

private noncomputable def stageSpec (i : kappa.ord.ToType)
    (prev : ∀ j < i, BetaNat × BetaNat) :
    {p : BetaNat × BetaNat //
      p.1 ∉ forbiddenBefore i prev ∧
      p.2 ∉ forbiddenBefore i prev ∧
      p.1 ≠ p.2 ∧
      ((Set.range (taskEquiv i).2).Infinite → (taskEquiv i).1 = true →
        p.1 ∈ closure (Set.range (taskEquiv i).2)) ∧
      ((Set.range (taskEquiv i).2).Infinite → (taskEquiv i).1 = false →
        p.2 ∈ closure (Set.range (taskEquiv i).2))} := by
  let F : Set BetaNat := forbiddenBefore i prev
  have hF : #F < kappa := mk_forbiddenBefore_lt_kappa i prev
  by_cases hinf : (Set.range (taskEquiv i).2).Infinite
  · cases hside : (taskEquiv i).1
    · have hexN := exists_mem_closure_diff_of_infinite hinf hF
      let n := Classical.choose hexN
      have hn := Classical.choose_spec hexN
      have hexM := exists_notMem_of_mk_lt_kappa (mk_union_singleton_lt_kappa hF n)
      let m := Classical.choose hexM
      have hm := Classical.choose_spec hexM
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, not_or] at hm hn
      exact ⟨(m, n), hm.2.1, hn.2, hm.2.2,
        fun _ htrue ↦ by simp at htrue, fun _ _ ↦ hn.1⟩
    · have hexM := exists_mem_closure_diff_of_infinite hinf hF
      let m := Classical.choose hexM
      have hm := Classical.choose_spec hexM
      have hexN := exists_notMem_of_mk_lt_kappa (mk_union_singleton_lt_kappa hF m)
      let n := Classical.choose hexN
      have hn := Classical.choose_spec hexN
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, not_or] at hm hn
      exact ⟨(m, n), hm.2, hn.2.1, Ne.symm hn.2.2,
        fun _ _ ↦ hm.1, fun _ hfalse ↦ by simp at hfalse⟩
  · have hexM := exists_notMem_of_mk_lt_kappa hF
    let m := Classical.choose hexM
    have hm := Classical.choose_spec hexM
    have hexN := exists_notMem_of_mk_lt_kappa (mk_union_singleton_lt_kappa hF m)
    let n := Classical.choose hexN
    have hn := Classical.choose_spec hexN
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, not_or] at hm hn
    exact ⟨(m, n), hm.2, hn.2.1, Ne.symm hn.2.2,
      fun h _ ↦ absurd h hinf, fun h _ ↦ absurd h hinf⟩

private noncomputable def stagePair : kappa.ord.ToType → BetaNat × BetaNat :=
  WellFounded.fix (inferInstance : WellFounded (· < ·)) fun i prev ↦ (stageSpec i prev).1

private lemma stagePair_spec (i : kappa.ord.ToType) :
    (stagePair i).1 ∉ forbiddenBefore i (fun j _ ↦ stagePair j) ∧
    (stagePair i).2 ∉ forbiddenBefore i (fun j _ ↦ stagePair j) ∧
    (stagePair i).1 ≠ (stagePair i).2 ∧
    ((Set.range (taskEquiv i).2).Infinite → (taskEquiv i).1 = true →
      (stagePair i).1 ∈ closure (Set.range (taskEquiv i).2)) ∧
    ((Set.range (taskEquiv i).2).Infinite → (taskEquiv i).1 = false →
      (stagePair i).2 ∈ closure (Set.range (taskEquiv i).2)) := by
  have heq : stagePair i = (stageSpec i (fun j _ ↦ stagePair j)).1 :=
    WellFounded.fix_eq _ (fun j prev ↦ (stageSpec j prev).1) i
  rw [heq]
  exact (stageSpec i (fun j _ ↦ stagePair j)).2

private lemma stagePair_notMem_forbiddenBefore (i : kappa.ord.ToType) :
    (stagePair i).1 ∉ forbiddenBefore i (fun j _ ↦ stagePair j) ∧
    (stagePair i).2 ∉ forbiddenBefore i (fun j _ ↦ stagePair j) ∧
    (stagePair i).1 ≠ (stagePair i).2 :=
  ⟨(stagePair_spec i).1, (stagePair_spec i).2.1, (stagePair_spec i).2.2.1⟩

private lemma stagePair_fst_mem_closure_of_true (i : kappa.ord.ToType)
    (hside : (taskEquiv i).1 = true) (hinf : (Set.range (taskEquiv i).2).Infinite) :
    (stagePair i).1 ∈ closure (Set.range (taskEquiv i).2) :=
  (stagePair_spec i).2.2.2.1 hinf hside

private lemma stagePair_snd_mem_closure_of_false (i : kappa.ord.ToType)
    (hside : (taskEquiv i).1 = false) (hinf : (Set.range (taskEquiv i).2).Infinite) :
    (stagePair i).2 ∈ closure (Set.range (taskEquiv i).2) :=
  (stagePair_spec i).2.2.2.2 hinf hside

private noncomputable def novakLeft : Set BetaNat :=
  Set.range (pure : ℕ → BetaNat) ∪ Set.range (fun i ↦ (stagePair i).1)

private noncomputable def novakRight : Set BetaNat :=
  Set.range (pure : ℕ → BetaNat) ∪ Set.range (fun i ↦ (stagePair i).2)

private lemma novakLeft_inter_novakRight :
    novakLeft ∩ novakRight = Set.range (pure : ℕ → BetaNat) := by
  ext x
  simp only [novakLeft, novakRight, Set.mem_inter_iff, Set.mem_union, Set.mem_range]
  refine ⟨?_, fun h ↦ ⟨Or.inl h, Or.inl h⟩⟩
  rintro ⟨hL, hR⟩
  rcases hL with hL | ⟨i, rfl⟩
  · exact hL
  rcases hR with hR | ⟨j, hj⟩
  · exact hR
  exfalso
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hmem : (stagePair i).1 ∈ forbiddenBefore j (fun k _ ↦ stagePair k) :=
      Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hlt⟩, Or.inl rfl⟩))
    exact (stagePair_notMem_forbiddenBefore j).2.1 (hj ▸ hmem)
  · exact (stagePair_notMem_forbiddenBefore i).2.2 hj.symm
  · have hmem : (stagePair j).2 ∈ forbiddenBefore i (fun k _ ↦ stagePair k) :=
      Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hgt⟩, Or.inr rfl⟩))
    exact (stagePair_notMem_forbiddenBefore i).1 (hj.symm ▸ hmem)

private lemma countablyCompactSpace_novakLeft : CountablyCompactSpace novakLeft := by
  rw [← limitPointCompactSpace_iff_countablyCompactSpace, limitPointCompactSpace_iff]
  intro A hA
  let S : Set BetaNat := (↑) '' A
  have hS : S.Infinite := hA.image Subtype.val_injective.injOn
  have : Infinite S := hS.to_subtype
  let e : ℕ ↪ S := Infinite.natEmbedding S
  let seq : ℕ → BetaNat := fun n ↦ (e n).1
  have hseq_inj : Function.Injective seq := fun m n hmn ↦
    e.injective (Subtype.ext hmn)
  have hseq_inf : (Set.range seq).Infinite := Set.infinite_range_of_injective hseq_inj
  let i : kappa.ord.ToType := taskEquiv.symm (true, seq)
  have hi : taskEquiv i = (true, seq) := taskEquiv.apply_symm_apply _
  have ha_cl : (stagePair i).1 ∈ closure (Set.range seq) := by
    have h1 := stagePair_fst_mem_closure_of_true i (congrArg Prod.fst hi)
      (by simpa [hi] using hseq_inf)
    simpa [hi] using h1
  have ha_notMem : (stagePair i).1 ∉ Set.range seq := by
    have h1 := (stagePair_notMem_forbiddenBefore i).1
    simp only [forbiddenBefore, hi, Set.mem_union] at h1
    exact fun h ↦ h1 (Or.inr h)
  have ha_mem : (stagePair i).1 ∈ novakLeft := Or.inr ⟨i, rfl⟩
  have hacc_seq : AccPt (stagePair i).1 (𝓟 (Set.range seq)) := by
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨y, hyU, hyseq⟩ := mem_closure_iff_nhds.mp ha_cl U hU
    exact ⟨y, ⟨hyU, hyseq⟩, fun heq ↦ ha_notMem (heq ▸ hyseq)⟩
  have hacc_S : AccPt (stagePair i).1 (𝓟 S) :=
    hacc_seq.mono (Filter.principal_mono.mpr (by
      rintro _ ⟨n, rfl⟩
      exact (e n).2))
  refine ⟨⟨(stagePair i).1, ha_mem⟩, ?_⟩
  rw [accPt_iff_nhds] at hacc_S ⊢
  intro U hU
  rw [nhds_induced] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  obtain ⟨y, ⟨hyW, hyS⟩, hyne⟩ := hacc_S W hW
  obtain ⟨a, haA, rfl⟩ := hyS
  exact ⟨a, ⟨hWU hyW, haA⟩, fun h ↦ hyne (congrArg Subtype.val h)⟩

private lemma countablyCompactSpace_novakRight : CountablyCompactSpace novakRight := by
  rw [← limitPointCompactSpace_iff_countablyCompactSpace, limitPointCompactSpace_iff]
  intro A hA
  let S : Set BetaNat := (↑) '' A
  have hS : S.Infinite := hA.image Subtype.val_injective.injOn
  have : Infinite S := hS.to_subtype
  let e : ℕ ↪ S := Infinite.natEmbedding S
  let seq : ℕ → BetaNat := fun n ↦ (e n).1
  have hseq_inj : Function.Injective seq := fun m n hmn ↦
    e.injective (Subtype.ext hmn)
  have hseq_inf : (Set.range seq).Infinite := Set.infinite_range_of_injective hseq_inj
  let i : kappa.ord.ToType := taskEquiv.symm (false, seq)
  have hi : taskEquiv i = (false, seq) := taskEquiv.apply_symm_apply _
  have ha_cl : (stagePair i).2 ∈ closure (Set.range seq) := by
    have h1 := stagePair_snd_mem_closure_of_false i (congrArg Prod.fst hi)
      (by simpa [hi] using hseq_inf)
    simpa [hi] using h1
  have ha_notMem : (stagePair i).2 ∉ Set.range seq := by
    have h1 := (stagePair_notMem_forbiddenBefore i).2.1
    simp only [forbiddenBefore, hi, Set.mem_union] at h1
    exact fun h ↦ h1 (Or.inr h)
  have ha_mem : (stagePair i).2 ∈ novakRight := Or.inr ⟨i, rfl⟩
  have hacc_seq : AccPt (stagePair i).2 (𝓟 (Set.range seq)) := by
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨y, hyU, hyseq⟩ := mem_closure_iff_nhds.mp ha_cl U hU
    exact ⟨y, ⟨hyU, hyseq⟩, fun heq ↦ ha_notMem (heq ▸ hyseq)⟩
  have hacc_S : AccPt (stagePair i).2 (𝓟 S) :=
    hacc_seq.mono (Filter.principal_mono.mpr (by
      rintro _ ⟨n, rfl⟩
      exact (e n).2))
  refine ⟨⟨(stagePair i).2, ha_mem⟩, ?_⟩
  rw [accPt_iff_nhds] at hacc_S ⊢
  intro U hU
  rw [nhds_induced] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  obtain ⟨y, ⟨hyW, hyS⟩, hyne⟩ := hacc_S W hW
  obtain ⟨a, haA, rfl⟩ := hyS
  exact ⟨a, ⟨hWU hyW, haA⟩, fun h ↦ hyne (congrArg Subtype.val h)⟩

private lemma not_isPseudocompact_novakProd :
    ¬ TopologicalSpace.IsPseudocompact (novakLeft × novakRight) := by
  classical
  rw [TopologicalSpace.isPseudocompact_iff]
  push Not
  let diagPt : ℕ → novakLeft × novakRight :=
    fun n ↦ (⟨pure n, Or.inl ⟨n, rfl⟩⟩, ⟨pure n, Or.inl ⟨n, rfl⟩⟩)
  let Δ : Set (novakLeft × novakRight) := Set.range diagPt
  have hΔ_closed : IsClosed Δ := by
    have heq : Δ = (fun z : novakLeft × novakRight ↦ (z.1.1, z.2.1)) ⁻¹'
        {p : BetaNat × BetaNat | p.1 = p.2} := by
      ext z
      simp only [Δ, diagPt, Set.mem_range, Set.mem_preimage, Set.mem_ofPred_eq]
      refine ⟨?_, fun h ↦ ?_⟩
      · rintro ⟨n, rfl⟩
        rfl
      · have hmem : z.1.1 ∈ novakLeft ∩ novakRight := ⟨z.1.2, h ▸ z.2.2⟩
        rw [novakLeft_inter_novakRight] at hmem
        rcases hmem with ⟨n, hn⟩
        refine ⟨n, Prod.ext (Subtype.ext hn) (Subtype.ext (hn.trans h))⟩
    rw [heq]
    exact isClosed_diagonal.preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hopen_pure : ∀ n : ℕ, IsOpen ({(pure n : BetaNat)} : Set BetaNat) := by
    intro n
    have heq : ({(pure n : BetaNat)} : Set BetaNat) = {u : BetaNat | {n} ∈ u} := by
      ext u
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
      refine ⟨fun h ↦ h ▸ rfl, fun hn ↦ ?_⟩
      ext s
      refine ⟨fun hs ↦ ?_, fun hns ↦ Filter.mem_of_superset hn (Set.singleton_subset_iff.mpr hns)⟩
      by_contra hns
      exact u.empty_notMem
        (Filter.mem_of_superset (Filter.inter_mem hn hs) fun x hx ↦ hns (hx.1 ▸ hx.2))
    rw [heq]
    exact ultrafilter_isOpen_basic {n}
  have hopen_diagPt : ∀ n : ℕ, IsOpen ({diagPt n} : Set (novakLeft × novakRight)) := by
    intro n
    have hL : IsOpen ({(⟨pure n, Or.inl ⟨n, rfl⟩⟩ : novakLeft)} : Set novakLeft) := by
      rw [isOpen_induced_iff]
      refine ⟨{pure n}, hopen_pure n, ?_⟩
      ext x
      simp [Subtype.ext_iff]
    have hR : IsOpen ({(⟨pure n, Or.inl ⟨n, rfl⟩⟩ : novakRight)} : Set novakRight) := by
      rw [isOpen_induced_iff]
      refine ⟨{pure n}, hopen_pure n, ?_⟩
      ext x
      simp [Subtype.ext_iff]
    simpa [diagPt, Set.singleton_prod_singleton] using hL.prod hR
  let gFun : novakLeft × novakRight → ℝ :=
    fun z ↦ if h : ∃ n : ℕ, z = diagPt n then (Nat.find h : ℝ) else 0
  have hgFun_diag : ∀ n : ℕ, gFun (diagPt n) = (n : ℝ) := by
    intro n
    have hex : ∃ m : ℕ, diagPt n = diagPt m := ⟨n, rfl⟩
    dsimp only [gFun]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hfind : Nat.find hex = n := by
      have hspec := Nat.find_spec hex
      have h1 : (diagPt n).1.1 = (diagPt (Nat.find hex)).1.1 := congrArg (fun z ↦ z.1.1) hspec
      exact Ultrafilter.pure_injective h1.symm
    rw [hfind]
  have hg_cont : Continuous gFun := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ Δ
    · rcases hz with ⟨n, rfl⟩
      refine (continuousAt_const (y := (n : ℝ))).congr ?_
      filter_upwards [(hopen_diagPt n).mem_nhds rfl] with w hw
      rw [Set.mem_singleton_iff.mp hw, hgFun_diag]
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hΔ_closed.isOpen_compl.mem_nhds hz] with w hw
      dsimp only [gFun]
      rw [dite_eq_right_of_eq_false (eq_false fun ⟨n, hn⟩ ↦ hw ⟨n, hn.symm⟩)]
  refine ⟨⟨gFun, hg_cont⟩, fun hbdd ↦ ?_⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ))).mp hbdd
  obtain ⟨N, hN⟩ := exists_nat_gt R
  have hmem : gFun (diagPt N) ∈ Metric.closedBall (0 : ℝ) R := hR ⟨diagPt N, rfl⟩
  rw [hgFun_diag, Metric.mem_closedBall, Real.dist_eq, _root_.sub_zero,
    abs_of_nonneg (Nat.cast_nonneg N)] at hmem
  linarith

end TransfiniteConstruction

section PublicTheorems

/-- Existence under standard Lean axioms of a Novák–Terasaka pair of Tychonoff countably compact
spaces $M, N$ whose product $M \times N$ is not pseudocompact. -/
theorem exists_novakTerasaka_pair :
    ∃ (M N : Type) (_ : TopologicalSpace M) (_ : TopologicalSpace N),
      T35Space M ∧ T35Space N ∧ CountablyCompactSpace M ∧ CountablyCompactSpace N ∧
      ¬ TopologicalSpace.IsPseudocompact (M × N) :=
  ⟨novakLeft, novakRight, inferInstance, inferInstance, inferInstance, inferInstance,
    countablyCompactSpace_novakLeft, countablyCompactSpace_novakRight,
    not_isPseudocompact_novakProd⟩

/-- Existence under standard Lean axioms of a sequence $(X_k)_{k \in \mathbb{N}}$ of Tychonoff,
countably compact (hence pseudocompact) spaces whose product $\prod_{k \in \mathbb{N}} X_k$ fails
to be pseudocompact. -/
theorem exists_t35_countablyCompact_not_isPseudocompact_pi :
    ∃ (X : ℕ → Type) (_ : ∀ k, TopologicalSpace (X k)),
      (∀ k, T35Space (X k)) ∧ (∀ k, CountablyCompactSpace (X k)) ∧
      (∀ k, TopologicalSpace.IsPseudocompact (X k)) ∧
      ¬ TopologicalSpace.IsPseudocompact (∀ k, X k) := by
  obtain ⟨M, N, tM, tN, hT35M, hT35N, hCCM, hCCN, hnotProd⟩ := exists_novakTerasaka_pair
  let pairSpace : Bool → Σ T : Type, TopologicalSpace T :=
    Bool.rec ⟨N, tN⟩ ⟨M, tM⟩
  have hT35_b : ∀ b : Bool, @T35Space (pairSpace b).1 (pairSpace b).2
    | true => hT35M
    | false => hT35N
  have hCC_b : ∀ b : Bool, @CountablyCompactSpace (pairSpace b).1 (pairSpace b).2
    | true => hCCM
    | false => hCCN
  have hPC_b : ∀ b : Bool, @TopologicalSpace.IsPseudocompact (pairSpace b).1 (pairSpace b).2 := by
    intro b
    let _ : TopologicalSpace (pairSpace b).1 := (pairSpace b).2
    have _ : CountablyCompactSpace (pairSpace b).1 := hCC_b b
    exact TopologicalSpace.IsPseudocompact.of_countablyCompactSpace
  refine ⟨fun k ↦ (pairSpace (decide (k % 2 = 0))).1,
    fun k ↦ (pairSpace (decide (k % 2 = 0))).2,
    fun k ↦ hT35_b (decide (k % 2 = 0)),
    fun k ↦ hCC_b (decide (k % 2 = 0)),
    fun k ↦ hPC_b (decide (k % 2 = 0)), ?_⟩
  let _ : ∀ k, TopologicalSpace (pairSpace (decide (k % 2 = 0))).1 :=
    fun k ↦ (pairSpace (decide (k % 2 = 0))).2
  intro hPiPC
  rw [TopologicalSpace.isPseudocompact_iff] at hPiPC hnotProd
  apply hnotProd
  intro g
  let π : (∀ k, (pairSpace (decide (k % 2 = 0))).1) → M × N := fun f ↦ (f 0, f 1)
  have hπ_cont : Continuous π := (continuous_apply 0).prodMk (continuous_apply 1)
  have hπ_surj : Function.Surjective π := by
    rintro ⟨m, n⟩
    let pick' : ∀ b : Bool, (pairSpace b).1
      | true => m
      | false => n
    exact ⟨fun k ↦ pick' (decide (k % 2 = 0)), rfl⟩
  have hrange : Set.range g = Set.range (g.comp ⟨π, hπ_cont⟩) := by
    ext r
    simp only [Set.mem_range, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ⟨π f, hf⟩⟩
    obtain ⟨f, rfl⟩ := hπ_surj p
    exact ⟨f, hp⟩
  rw [hrange]
  exact hPiPC (g.comp ⟨π, hπ_cont⟩)

end PublicTheorems

end Papers.arxiv_1712_09820
