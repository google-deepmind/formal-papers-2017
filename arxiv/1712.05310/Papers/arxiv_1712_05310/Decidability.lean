module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans van Ditmarsch, Tim French,
   "Quantifying over Boolean announcements", arXiv:1712.05310, https://arxiv.org/abs/1712.05310,
   DOI: https://doi.org/10.46298/lmcs-18(1:20)2022. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_1712_05310.Closure
import Mathlib.Tactic.FinCases

/-!
# Section 5 `φ`-Projection (`\overline{M}`) and Verified Refutations

This module formalizes the `φ`-projection `\overline{M}` (`Definition def:phiproj`,
`3bapal.tex:1091-1106`) and proves counterexamples under all standing hypotheses refuting Section
5's filtration/projection lemmas and Corollary `everythingtogether` (`3bapal.tex:1122-1302`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **`φ`-projection** (`Definition def:phiproj`, `3bapal.tex:1091-1106`):
  `worldTheory`, `setTheory`, `projWorld`, `projWorld_isMaximalPhiSet`, `phiProjRawRel`,
  `phiProjEquivModel`, and `phiProjFiltModel`.
* **Verified refutations under standing hypotheses** (`[Countable A] [Nontrivial A] [Countable P]
  [Infinite P]`, witnessed jointly by `decidability_standing_hypotheses_nonvacuous`):
  - `not_transitive_phiProjRawRel`: refutes transitivity of `~^{\overline{M}}_a` (`def:phiproj`
    Clause 2, `3bapal.tex:1102-1103`) on a 4-state S5 model for `φ = p`;
  - `not_phiProj_mem_canonicalClosureModels`: refutes Lemma `lem:cannonical`
    (`3bapal.tex:1226-1228`, `∀ M, \overline{M} ∈ C(φ)`);
  - `not_satisfies_iff_phiProj`: refutes Lemma `lem:phiproj` (`3bapal.tex:1122-1125`,
    `M_s ⊨ ψ ↔ \overline{M}_{\overline{s}} ⊨ ψ`) for both `phiProjEquivModel` and
    `phiProjFiltModel`;
  - `not_satisfiable_iff_exists_canonicalClosureModel` and
    `not_satisfiable_iff_exists_inclusiveClosureModel`: refute Corollary `everythingtogether`
    (`3bapal.tex:1297-1302`) under both exclusive-or and inclusive-or readings of `def:sigma`.
-/

public section

namespace Papers.arxiv_1712_05310

open PaperLib

universe u v w

section PhiProjectionAndRefutations

variable {A : Type u} {P : Type v}

private lemma toFormula_neg_eq (ψ : AanfFormula A P) :
    ψ.neg.toFormula = ψ.toFormula.neg := rfl

private lemma toFormula_and_eq (ψ₁ ψ₂ : AanfFormula A P) :
    (ψ₁.and ψ₂).toFormula = ψ₁.toFormula.and ψ₂.toFormula := rfl

private lemma toFormula_know_eq (a : A) (ψ : AanfFormula A P) :
    (AanfFormula.know a ψ).toFormula = .know a ψ.toFormula := rfl

private lemma toFormula_annBox_eq (α ψ : AanfFormula A P) :
    (AanfFormula.annBox α ψ).toFormula = .ann α.toFormula (.box ψ.toFormula) := rfl

private lemma closure_atom_eq [DecidableEq A] [DecidableEq P] (p : P) :
    (AanfFormula.atom p : AanfFormula A P).closure = {.atom p, .neg (.atom p)} := rfl

private lemma closure_annBox_eq [DecidableEq A] [DecidableEq P] (α ψ : AanfFormula A P) :
    (AanfFormula.annBox α ψ).closure =
      insert (.annBox α ψ) (insert (.neg (.annBox α ψ)) (α.closure ∪ ψ.closure)) := rfl

private lemma closure_know_eq [DecidableEq A] [DecidableEq P] (a : A) (ψ : AanfFormula A P) :
    (AanfFormula.know a ψ).closure =
      ψ.closure ∪ ψ.closure.biUnion (fun χ ↦ {.know a χ, .neg (.know a χ)}) := rfl

/-- Closure theory `u^φ = {ψ' ∈ cl(φ) | M_u ⊨ ψ'}` of world `u` (`3bapal.tex:1092`). -/
noncomputable def worldTheory [DecidableEq A] [DecidableEq P] {S : Type w}
    (φ : AanfFormula A P) (M : EpistemicModel A P S) (u : S) : Finset (AanfFormula A P) := by
  classical
  exact φ.closure.filter (fun ψ ↦ EpistemicKripke.Satisfies M u ψ.toFormula)

@[simp]
lemma mem_worldTheory_iff [DecidableEq A] [DecidableEq P] {S : Type w}
    (φ : AanfFormula A P) (M : EpistemicModel A P S) (u : S) (ψ : AanfFormula A P) :
    ψ ∈ worldTheory φ M u ↔ ψ ∈ φ.closure ∧ EpistemicKripke.Satisfies M u ψ.toFormula := by
  classical
  simp [worldTheory]

lemma worldTheory_subset_closure [DecidableEq A] [DecidableEq P] {S : Type w}
    (φ : AanfFormula A P) (M : EpistemicModel A P S) (u : S) :
    worldTheory φ M u ⊆ φ.closure := by
  intro ψ hψ
  exact ((mem_worldTheory_iff φ M u ψ).mp hψ).1

/-- Set projection `T^φ = {s^φ | s ∈ T} ∈ ℘(℘(cl(φ)))` (`3bapal.tex:1093`). -/
noncomputable def setTheory [DecidableEq A] [DecidableEq P] {S : Type w}
    (φ : AanfFormula A P) (M : EpistemicModel A P S) (T : Set S) :
    Finset (Finset (AanfFormula A P)) := by
  classical
  exact φ.closure.powerset.filter (fun σ ↦ ∃ s ∈ T, worldTheory φ M s = σ)

@[simp]
lemma mem_setTheory_iff [DecidableEq A] [DecidableEq P] {S : Type w}
    (φ : AanfFormula A P) (M : EpistemicModel A P S) (T : Set S)
    (σ : Finset (AanfFormula A P)) :
    σ ∈ setTheory φ M T ↔ ∃ s ∈ T, worldTheory φ M s = σ := by
  classical
  simp only [setTheory, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun ⟨s, hs, hEq⟩ ↦ ⟨hEq ▸ worldTheory_subset_closure φ M s, s, hs, hEq⟩⟩

lemma setTheory_mem_powerset_powerset [DecidableEq A] [DecidableEq P] {S : Type w}
    (φ : AanfFormula A P) (M : EpistemicModel A P S) (T : Set S) :
    setTheory φ M T ∈ φ.closure.powerset.powerset := by
  classical
  rw [Finset.mem_powerset]
  exact Finset.filter_subset _ _

/-- Projected world `\overline{s} ⊆ cl*(φ)` of `s : S` (`3bapal.tex:1097`). -/
noncomputable def projWorld [DecidableEq A] [DecidableEq P] {S : Type w}
    (φ : AanfFormula A P) (fresh : FreshIndexing φ) (M : EpistemicModel A P S) (s : S) :
    Finset (AanfFormula A P) := by
  classical
  exact worldTheory φ M s ∪
    (Finset.univ.filter (fun Φ : {Φ // Φ ∈ φ.closure.powerset.powerset} ↦
      ∃ p : P, s ∈ M.val p ∧ setTheory φ M (M.val p) = Φ.1)).image
      (fun Φ ↦ .atom (fresh Φ).1)

lemma mem_projWorld_closure_iff [DecidableEq A] [DecidableEq P] {S : Type w}
    (φ : AanfFormula A P) (fresh : FreshIndexing φ) (M : EpistemicModel A P S) (s : S)
    {ψ : AanfFormula A P} (hψ : ψ ∈ φ.closure) :
    ψ ∈ projWorld φ fresh M s ↔ EpistemicKripke.Satisfies M s ψ.toFormula := by
  classical
  simp only [projWorld, Finset.mem_union, mem_worldTheory_iff, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨hψ, h⟩⟩
  rcases h with ⟨_, h⟩ | ⟨Φ, _, hEq⟩
  · exact h
  · exfalso
    subst hEq
    exact (fresh Φ).2 ((φ.atom_mem_closure_iff _).mp hψ)

/-- Every projected world `\overline{s}` is a maximal `φ`-set (`3bapal.tex:1096, 1233`). -/
lemma projWorld_isMaximalPhiSet [DecidableEq A] [DecidableEq P] {S : Type w}
    (φ : AanfFormula A P) (fresh : FreshIndexing φ) (M : EpistemicModel A P S) (s : S) :
    IsMaximalPhiSet φ fresh (projWorld φ fresh M s) where
  subset ψ hψ := by
    classical
    simp only [projWorld, Finset.mem_union, mem_worldTheory_iff, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at hψ
    rcases hψ with ⟨h₁, _⟩ | ⟨Φ, _, rfl⟩
    · exact closure_subset_extClosure φ fresh h₁
    · exact atom_fresh_mem_extClosure φ fresh Φ
  neg_iff ψ hneg := by
    have hψ : ψ ∈ φ.closure := φ.mem_closure_of_neg_mem hneg
    rw [mem_projWorld_closure_iff φ fresh M s hneg, mem_projWorld_closure_iff φ fresh M s hψ,
      toFormula_neg_eq, EpistemicKripke.satisfies_neg]
  and_iff ψ₁ ψ₂ hand := by
    rcases φ.mem_closure_of_and_mem hand with ⟨h₁, h₂⟩
    rw [mem_projWorld_closure_iff φ fresh M s hand, mem_projWorld_closure_iff φ fresh M s h₁,
      mem_projWorld_closure_iff φ fresh M s h₂, toFormula_and_eq, EpistemicKripke.satisfies_and]
  know_refl a ψ hknow hk := by
    have hψ : ψ ∈ φ.closure := φ.mem_closure_of_know_mem hknow
    rw [mem_projWorld_closure_iff φ fresh M s hψ]
    have hsat := (mem_projWorld_closure_iff φ fresh M s hknow).mp hk
    rw [toFormula_know_eq, EpistemicKripke.satisfies_know] at hsat
    exact hsat s (M.rel_refl a s)

/-- Domain `S^{\overline{M}} = {\overline{s} | s ∈ S^M}` of the `φ`-projection
(`3bapal.tex:1101`). -/
@[expose]
noncomputable def projWorlds [DecidableEq A] [DecidableEq P] {S : Type w}
    (φ : AanfFormula A P) (fresh : FreshIndexing φ) (M : EpistemicModel A P S) :
    Set (Finset (AanfFormula A P)) :=
  Set.range (projWorld φ fresh M)

/-- Projected point `\overline{s} ∈ S^{\overline{M}}`. -/
@[expose]
noncomputable def projPoint [DecidableEq A] [DecidableEq P] {S : Type w}
    (φ : AanfFormula A P) (fresh : FreshIndexing φ) (M : EpistemicModel A P S) (s : S) :
    ↥(projWorlds φ fresh M) :=
  ⟨projWorld φ fresh M s, s, rfl⟩

/-- Literal accessibility relation `~^{\overline{M}}_a` from Definition `def:phiproj` Clause 2
(`3bapal.tex:1102-1103`). -/
@[expose]
def phiProjRawRel [DecidableEq A] [DecidableEq P] {S : Type w}
    (φ : AanfFormula A P) (fresh : FreshIndexing φ) (M : EpistemicModel A P S) (a : A)
    (σ τ : ↥(projWorlds φ fresh M)) : Prop :=
  ∃ s t : S, M.Rel a s t ∧ projWorld φ fresh M s = σ.1 ∧ projWorld φ fresh M t = τ.1

/-- Equivalence-closure completion of `\overline{M}` (Definition `def:phiproj`,
`3bapal.tex:1100-1105`, taking `Relation.EqvGen` so `~^{\overline{M}}_a` is an S5 equivalence
relation). -/
@[expose]
noncomputable def phiProjEquivModel [DecidableEq A] [DecidableEq P] {S : Type w}
    (φ : AanfFormula A P) (fresh : FreshIndexing φ) (M : EpistemicModel A P S) :
    ClosureModel A P where
  worlds := projWorlds φ fresh M
  kripke := EpistemicKripke.ofEquiv
    (fun a σ τ ↦ Relation.EqvGen (phiProjRawRel φ fresh M a) σ τ)
    (fun _ ↦ ⟨fun _ ↦ .refl _, fun h ↦ .symm _ _ h, fun h₁ h₂ ↦ .trans _ _ _ h₁ h₂⟩)
    (fun p ↦ {σ | .atom p ∈ σ.1})

/-- Filtration completion of `\overline{M}`, equipping `S^{\overline{M}}` with the relation of
Definition `def:cannonicalmodelsets` Clause 2 (`3bapal.tex:1054-1055`). -/
@[expose]
noncomputable def phiProjFiltModel [DecidableEq A] [DecidableEq P] {S : Type w}
    (φ : AanfFormula A P) (fresh : FreshIndexing φ) (M : EpistemicModel A P S) :
    ClosureModel A P where
  worlds := projWorlds φ fresh M
  kripke := EpistemicKripke.ofEquiv
    (fun a σ τ ↦ ∀ ψ, .know a ψ ∈ φ.closure → (.know a ψ ∈ σ.1 ↔ .know a ψ ∈ τ.1))
    (fun _ ↦ ⟨fun _ _ _ ↦ Iff.rfl, fun h ψ hp ↦ (h ψ hp).symm,
      fun h₁ h₂ ψ hp ↦ (h₁ ψ hp).trans (h₂ ψ hp)⟩)
    (fun p ↦ {σ | .atom p ∈ σ.1})

private lemma exists_pair_ne_of_infinite [Infinite P] : ∃ p q : P, p ≠ q := by
  classical
  obtain ⟨p, _⟩ := Infinite.exists_notMem_finset (∅ : Finset P)
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset ({p} : Finset P)
  exact ⟨p, q, fun h ↦ hq (Finset.mem_singleton.mpr h.symm)⟩

/-- Refutation of transitivity for the literal relation `phiProjRawRel` of Definition `def:phiproj`
Clause 2 (`3bapal.tex:1102-1103`): even for `φ = p`, `~^{\overline{M}}_a` is not transitive on a
4-state S5 model. -/
theorem not_transitive_phiProjRawRel
    [Nontrivial A] [DecidableEq A] [Infinite P] [DecidableEq P] :
    ∃ (φ : AanfFormula A P) (fresh : FreshIndexing φ)
      (M : EpistemicModel A P (Fin 4)) (a₀ : A),
      ¬ (∀ x y z, phiProjRawRel φ fresh M a₀ x y →
          phiProjRawRel φ fresh M a₀ y z → phiProjRawRel φ fresh M a₀ x z) := by
  classical
  obtain ⟨a₀, _⟩ := exists_pair_ne A
  obtain ⟨p, q, hpq⟩ := exists_pair_ne_of_infinite (P := P)
  let φ : AanfFormula A P := .atom p
  rcases nonempty_freshIndexing φ with ⟨fresh⟩
  let M : EpistemicModel A P (Fin 4) :=
    EpistemicKripke.ofEquiv
      (fun _ x y ↦ x.1 / 2 = y.1 / 2)
      (fun _ ↦ ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩)
      (fun r ↦ if r = p then {(1 : Fin 4), 2} else if r = q then {(0 : Fin 4)} else ∅)
  refine ⟨φ, fresh, M, a₀, fun htrans ↦ ?_⟩
  have hwt12 : worldTheory φ M 1 = worldTheory φ M 2 := by
    ext ψ
    simp only [mem_worldTheory_iff, φ, closure_atom_eq, Finset.mem_insert,
      Finset.mem_singleton]
    have h1p : EpistemicKripke.Satisfies M 1 (.atom p) := by
      change (1 : Fin 4) ∈ M.val p
      simp [M]
    have h2p : EpistemicKripke.Satisfies M 2 (.atom p) := by
      change (2 : Fin 4) ∈ M.val p
      simp [M]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl, hsat⟩
      · exact ⟨Or.inl rfl, h2p⟩
      · rw [toFormula_neg_eq, EpistemicKripke.satisfies_neg] at hsat
        exact (hsat h1p).elim
    · rintro ⟨rfl | rfl, hsat⟩
      · exact ⟨Or.inl rfl, h1p⟩
      · rw [toFormula_neg_eq, EpistemicKripke.satisfies_neg] at hsat
        exact (hsat h2p).elim
  have hval12 : ∀ r : P, (1 : Fin 4) ∈ M.val r ↔ (2 : Fin 4) ∈ M.val r := fun r ↦ by
    by_cases hrp : r = p <;> by_cases hrq : r = q <;> simp_all [M]
  have hproj12 : projWorld φ fresh M 1 = projWorld φ fresh M 2 := by
    simp only [projWorld, hwt12, hval12]
  have hr01 : phiProjRawRel φ fresh M a₀ (projPoint φ fresh M 0) (projPoint φ fresh M 1) :=
    ⟨0, 1, by simp [M], rfl, rfl⟩
  have hr13 : phiProjRawRel φ fresh M a₀ (projPoint φ fresh M 1) (projPoint φ fresh M 3) :=
    ⟨2, 3, by simp [M], hproj12.symm, rfl⟩
  rcases htrans _ _ _ hr01 hr13 with ⟨s, t, hrel, hs0, ht3⟩
  have hp_cl : AanfFormula.atom p ∈ φ.closure := φ.self_mem_closure
  have hp_not : ∀ {u w : Fin 4}, projWorld φ fresh M u = projWorld φ fresh M w →
      w ∉ M.val p → u ∉ M.val p := fun {u w} huw hwp hup ↦
    hwp ((mem_projWorld_closure_iff φ fresh M w hp_cl).mp
      (huw ▸ (mem_projWorld_closure_iff φ fresh M u hp_cl).mpr hup))
  have hp_not_s : (s : Fin 4) ∉ M.val p := hp_not hs0 (by simp [M])
  have hp_not_t : (t : Fin 4) ∉ M.val p := hp_not ht3 (by simp [M])
  let Φq : {Φ // Φ ∈ φ.closure.powerset.powerset} :=
    ⟨setTheory φ M (M.val q), setTheory_mem_powerset_powerset φ M (M.val q)⟩
  have hfq_0 : .atom (fresh Φq).1 ∈ projWorld φ fresh M 0 := by
    simp only [projWorld, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact Or.inr ⟨Φq, ⟨q, by simp [M, hpq.symm], rfl⟩, rfl⟩
  have hfq_not_3 : .atom (fresh Φq).1 ∉ projWorld φ fresh M 3 := by
    simp only [projWorld, Finset.mem_union, mem_worldTheory_iff, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    refine ⟨fun h ↦ (fresh Φq).2 ((φ.atom_mem_closure_iff _).mp h.1), ?_⟩
    rintro ⟨Φ, ⟨r, h3r, _⟩, _⟩
    by_cases hrp : r = p
    · subst hrp; simp [M] at h3r
    · by_cases hrq : r = q
      · subst hrq; simp [M, hpq.symm] at h3r
      · simp [M, hrp, hrq] at h3r
  have hs_eq_0 : s = 0 := by
    fin_cases s
    · rfl
    · exact (hp_not_s (by simp [M])).elim
    · exact (hp_not_s (by simp [M])).elim
    · change projWorld φ fresh M 3 = projWorld φ fresh M 0 at hs0
      rw [← hs0] at hfq_0
      exact (hfq_not_3 hfq_0).elim
  have ht_eq_3 : t = 3 := by
    fin_cases t
    · change projWorld φ fresh M 0 = projWorld φ fresh M 3 at ht3
      rw [ht3] at hfq_0
      exact (hfq_not_3 hfq_0).elim
    · exact (hp_not_t (by simp [M])).elim
    · exact (hp_not_t (by simp [M])).elim
    · rfl
  subst hs_eq_0; subst ht_eq_3
  simp [M] at hrel

/-- Refutation of Lemma `lem:cannonical` (`3bapal.tex:1226-1228`, `∀ M, \overline{M} ∈ C(φ)`):
for `φ = p` and a 2-state discrete model `M` on `Bool`, `phiProjRawRel` is already an S5
equivalence relation (`Eq`), yet `\overline{M} ∉ C(p) = Γ_0(p)` because `cl(p)` contains no `K_a`
formulas so `def:cannonicalmodelsets` Clause 2 requires universal accessibility while
`\overline{true} ≁_a \overline{false}` in `\overline{M}`. -/
theorem not_phiProj_mem_canonicalClosureModels
    [Nontrivial A] [DecidableEq A] [Infinite P] [DecidableEq P] :
    ∃ (φ : AanfFormula A P) (fresh : FreshIndexing φ) (M : EpistemicModel A P Bool),
      (∀ a, Equivalence (phiProjRawRel φ fresh M a)) ∧
      ¬ IsCanonicalClosureModel φ fresh (phiProjEquivModel φ fresh M) := by
  classical
  obtain ⟨a₀, _⟩ := exists_pair_ne A
  obtain ⟨p, _⟩ := Infinite.exists_notMem_finset (∅ : Finset P)
  let φ : AanfFormula A P := .atom p
  rcases nonempty_freshIndexing φ with ⟨fresh⟩
  let M : EpistemicModel A P Bool :=
    EpistemicKripke.ofEquiv
      (fun _ x y ↦ x = y)
      (fun _ ↦ ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩)
      (fun r ↦ if r = p then {true} else ∅)
  have hraw_eq : ∀ a (σ τ : ↥(projWorlds φ fresh M)),
      phiProjRawRel φ fresh M a σ τ ↔ σ = τ := by
    intro a σ τ
    constructor
    · rintro ⟨s, t, hst, hs, ht⟩
      have hEq : s = t := hst
      subst hEq
      exact Subtype.ext (hs.symm.trans ht)
    · rintro rfl
      rcases σ.2 with ⟨s, hs⟩
      exact ⟨s, s, rfl, hs, hs⟩
  refine ⟨φ, fresh, M, fun a ↦ ⟨fun σ ↦ (hraw_eq a σ σ).mpr rfl,
    fun h ↦ (hraw_eq a _ _).mpr ((hraw_eq a _ _).mp h).symm,
    fun h₁ h₂ ↦ (hraw_eq a _ _).mpr (((hraw_eq a _ _).mp h₁).trans ((hraw_eq a _ _).mp h₂))⟩,
    fun hcan ↦ ?_⟩
  have hzero : IsZeroClosureModel φ fresh (phiProjEquivModel φ fresh M) := hcan
  have hall_k : ∀ ψ, .know a₀ ψ ∈ φ.closure →
      (.know a₀ ψ ∈ (projPoint φ fresh M true).1 ↔ .know a₀ ψ ∈ (projPoint φ fresh M false).1) := by
    intro ψ hk
    simp [φ] at hk
  have hrel : (phiProjEquivModel φ fresh M).kripke.Rel a₀
      (projPoint φ fresh M true) (projPoint φ fresh M false) :=
    (hzero.rel_iff a₀ _ _).mpr hall_k
  have heqv : Relation.EqvGen (phiProjRawRel φ fresh M a₀)
      (projPoint φ fresh M true) (projPoint φ fresh M false) := hrel
  have heq_gen : ∀ {x y : ↥(projWorlds φ fresh M)},
      Relation.EqvGen (phiProjRawRel φ fresh M a₀) x y → x = y := by
    intro x y h
    induction h with
    | rel x y hxy => exact (hraw_eq a₀ x y).mp hxy
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have heq_pt : projPoint φ fresh M true = projPoint φ fresh M false := heq_gen heqv
  have hp_cl : AanfFormula.atom p ∈ φ.closure := φ.self_mem_closure
  have hp_true : .atom p ∈ (projPoint φ fresh M true).1 :=
    (mem_projWorld_closure_iff φ fresh M true hp_cl).mpr
      (show true ∈ M.val p by simp [M])
  have hp_false : .atom p ∈ (projPoint φ fresh M false).1 := heq_pt ▸ hp_true
  have hfalse : false ∈ M.val p :=
    (mem_projWorld_closure_iff φ fresh M false hp_cl).mp hp_false
  simp [M] at hfalse

/-- Refutation of Lemma `lem:phiproj` (`3bapal.tex:1122-1125`,
`∀ ψ ∈ cl(φ), M_s ⊨ ψ ↔ \overline{M}_{\overline{s}} ⊨ ψ`): for `φ = [q]□(K_{a₀} p)` on a 5-state
model `M`, `M_0 ⊨ φ`, whereas `\overline{1} = \overline{3}` merges the `a₀`-classes of
`\overline{0}` and `\overline{2}` prior to announcing `q`, falsifying `φ` at `\overline{0}` in both
`phiProjEquivModel` and `phiProjFiltModel`. -/
theorem not_satisfies_iff_phiProj
    [Nontrivial A] [DecidableEq A] [Infinite P] [DecidableEq P] :
    ∃ (φ : AanfFormula A P) (fresh : FreshIndexing φ)
      (M : EpistemicModel A P (Fin 5)),
      φ ∈ φ.closure ∧
      EpistemicKripke.Satisfies M 0 φ.toFormula ∧
      ¬ EpistemicKripke.Satisfies (phiProjEquivModel φ fresh M).kripke
          (projPoint φ fresh M 0) φ.toFormula ∧
      ¬ EpistemicKripke.Satisfies (phiProjFiltModel φ fresh M).kripke
          (projPoint φ fresh M 0) φ.toFormula := by
  classical
  obtain ⟨a₀, _⟩ := exists_pair_ne A
  obtain ⟨p, q, hpq⟩ := exists_pair_ne_of_infinite (P := P)
  let φ : AanfFormula A P := .annBox (.atom q) (.know a₀ (.atom p))
  rcases nonempty_freshIndexing φ with ⟨fresh⟩
  let M : EpistemicModel A P (Fin 5) :=
    EpistemicKripke.ofEquiv
      (fun _ x y ↦ (x.1 < 2 ↔ y.1 < 2))
      (fun _ ↦ ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩)
      (fun r ↦ if r = p then {(0 : Fin 5), 4} else if r = q then {(0 : Fin 5), 2} else ∅)
  have hM0 : EpistemicKripke.Satisfies M 0 φ.toFormula := by
    simp only [φ, toFormula_annBox_eq, toFormula_know_eq, EpistemicKripke.satisfies_ann,
      EpistemicKripke.satisfies_box, EpistemicKripke.satisfies_know,
      EpistemicKripke.announce_eq_restrict]
    intro h0q φ₀ h0φ t htrel
    rcases t with ⟨⟨u, huq⟩, _⟩
    have hu0 : u = 0 := by
      have hlt : u.1 < 2 := (by simpa [M] using htrel : (0 : ℕ) < 2 ↔ u.1 < 2).mp (by omega)
      fin_cases u
      · rfl
      · exfalso
        change (1 : Fin 5) ∈ M.val q at huq
        simp [M, hpq.symm] at huq
      · dsimp at hlt; omega
      · dsimp at hlt; omega
      · dsimp at hlt; omega
    subst hu0
    change (0 : Fin 5) ∈ M.val p
    simp [M]
  have hsat13 : ∀ ψ ∈ φ.closure,
      (EpistemicKripke.Satisfies M 1 ψ.toFormula ↔
        EpistemicKripke.Satisfies M 3 ψ.toFormula) := by
    have hkp1 : ¬ EpistemicKripke.Satisfies M 1 (.know a₀ (.atom p)) := fun h ↦ by
      rw [EpistemicKripke.satisfies_know] at h
      have h1 : (1 : Fin 5) ∈ M.val p := h 1 (M.rel_refl a₀ 1)
      simp [M] at h1
    have hkp3 : ¬ EpistemicKripke.Satisfies M 3 (.know a₀ (.atom p)) := fun h ↦ by
      rw [EpistemicKripke.satisfies_know] at h
      have h2 : (2 : Fin 5) ∈ M.val p := h 2 (by simp [M])
      simp [M] at h2
    have hknp1 : ¬ EpistemicKripke.Satisfies M 1 (.know a₀ (.neg (.atom p))) := fun h ↦ by
      rw [EpistemicKripke.satisfies_know] at h
      have h0 := h 0 (by simp [M])
      rw [EpistemicKripke.satisfies_neg] at h0
      exact h0 (show (0 : Fin 5) ∈ M.val p by simp [M])
    have hknp3 : ¬ EpistemicKripke.Satisfies M 3 (.know a₀ (.neg (.atom p))) := fun h ↦ by
      rw [EpistemicKripke.satisfies_know] at h
      have h4 := h 4 (by simp [M])
      rw [EpistemicKripke.satisfies_neg] at h4
      exact h4 (show (4 : Fin 5) ∈ M.val p by simp [M])
    have hq1 : ¬ EpistemicKripke.Satisfies M 1 (.atom q) := by
      change (1 : Fin 5) ∉ M.val q; simp [M, hpq.symm]
    have hq3 : ¬ EpistemicKripke.Satisfies M 3 (.atom q) := by
      change (3 : Fin 5) ∉ M.val q; simp [M, hpq.symm]
    have hp1 : ¬ EpistemicKripke.Satisfies M 1 (.atom p) := by
      change (1 : Fin 5) ∉ M.val p; simp [M]
    have hp3 : ¬ EpistemicKripke.Satisfies M 3 (.atom p) := by
      change (3 : Fin 5) ∉ M.val p; simp [M]
    have hann1 : EpistemicKripke.Satisfies M 1 φ.toFormula := by
      rw [show φ.toFormula = .ann (.atom q) (.box (.know a₀ (.atom p))) from rfl,
        EpistemicKripke.satisfies_ann]
      exact fun h ↦ (hq1 h).elim
    have hann3 : EpistemicKripke.Satisfies M 3 φ.toFormula := by
      rw [show φ.toFormula = .ann (.atom q) (.box (.know a₀ (.atom p))) from rfl,
        EpistemicKripke.satisfies_ann]
      exact fun h ↦ (hq3 h).elim
    intro ψ hψ
    simp only [φ, closure_annBox_eq, closure_know_eq, closure_atom_eq, Finset.mem_insert,
      Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton] at hψ
    rcases hψ with rfl | rfl | (rfl | rfl) | ((rfl | rfl) | ⟨χ, rfl | rfl, rfl | rfl⟩)
    · exact iff_of_true hann1 hann3
    · simp only [toFormula_neg_eq, EpistemicKripke.satisfies_neg]
      exact not_congr (iff_of_true hann1 hann3)
    · exact iff_of_false hq1 hq3
    · simp only [toFormula_neg_eq, EpistemicKripke.satisfies_neg]
      exact not_congr (iff_of_false hq1 hq3)
    · exact iff_of_false hp1 hp3
    · simp only [toFormula_neg_eq, EpistemicKripke.satisfies_neg]
      exact not_congr (iff_of_false hp1 hp3)
    · simp only [toFormula_know_eq]
      exact iff_of_false hkp1 hkp3
    · simp only [toFormula_neg_eq, toFormula_know_eq, EpistemicKripke.satisfies_neg]
      exact not_congr (iff_of_false hkp1 hkp3)
    · simp only [toFormula_know_eq, toFormula_neg_eq]
      exact iff_of_false hknp1 hknp3
    · simp only [toFormula_neg_eq, toFormula_know_eq, EpistemicKripke.satisfies_neg]
      exact not_congr (iff_of_false hknp1 hknp3)
  have hwt13 : worldTheory φ M 1 = worldTheory φ M 3 := by
    ext ψ
    simp only [mem_worldTheory_iff]
    exact and_congr_right fun hψ ↦ hsat13 ψ hψ
  have hproj_empty : ∀ u : Fin 5, (∀ r : P, u ∉ M.val r) →
      projWorld φ fresh M u = worldTheory φ M u := fun u hu ↦ by
    ext ψ
    simp only [projWorld, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, or_iff_left_iff_imp]
    rintro ⟨Φ, ⟨r, hr, _⟩, _⟩
    exact (hu r hr).elim
  have hval_empty : ∀ u : Fin 5, u = 1 ∨ u = 3 → ∀ r : P, u ∉ M.val r := by
    rintro u (rfl | rfl) r <;> by_cases hrp : r = p <;> by_cases hrq : r = q <;>
      simp_all [M]
  have hproj13 : projWorld φ fresh M 1 = projWorld φ fresh M 3 := by
    rw [hproj_empty 1 (hval_empty 1 (Or.inl rfl)),
      hproj_empty 3 (hval_empty 3 (Or.inr rfl)), hwt13]
  have hq_cl : AanfFormula.atom q ∈ φ.closure := by simp [φ]
  have hp_cl : AanfFormula.atom p ∈ φ.closure := by simp [φ]
  have h0q_proj : .atom q ∈ (projPoint φ fresh M 0).1 :=
    (mem_projWorld_closure_iff φ fresh M 0 hq_cl).mpr
      (show (0 : Fin 5) ∈ M.val q by simp [M, hpq.symm])
  have h2q_proj : .atom q ∈ (projPoint φ fresh M 2).1 :=
    (mem_projWorld_closure_iff φ fresh M 2 hq_cl).mpr
      (show (2 : Fin 5) ∈ M.val q by simp [M, hpq.symm])
  have h2notp_proj : .atom p ∉ (projPoint φ fresh M 2).1 := by
    change .atom p ∈ projWorld φ fresh M 2 → False
    rw [mem_projWorld_closure_iff φ fresh M 2 hp_cl]
    change (2 : Fin 5) ∈ M.val p → False
    simp [M]
  have hrefute_of_rel : ∀ (N : ClosureModel A P), N.worlds = projWorlds φ fresh M →
      (∀ (σ : ↥N.worlds) (r : P), σ ∈ N.kripke.val r ↔ .atom r ∈ σ.1) →
      ∀ (p0 p2 : ↥N.worlds), p0.1 = (projPoint φ fresh M 0).1 →
        p2.1 = (projPoint φ fresh M 2).1 → N.kripke.Rel a₀ p0 p2 →
        ¬ EpistemicKripke.Satisfies N.kripke p0 φ.toFormula := by
    intro N _ hNval p0 p2 hp0 hp2 hrel02 hsat
    simp only [φ, toFormula_annBox_eq, toFormula_know_eq, EpistemicKripke.satisfies_ann,
      EpistemicKripke.satisfies_box, EpistemicKripke.satisfies_know,
      EpistemicKripke.announce_eq_restrict] at hsat
    have hp0q : EpistemicKripke.Satisfies N.kripke p0 (.atom q) :=
      (hNval p0 q).mpr (hp0 ▸ h0q_proj)
    have hp2q : EpistemicKripke.Satisfies N.kripke p2 (.atom q) :=
      (hNval p2 q).mpr (hp2 ▸ h2q_proj)
    let u0 : EpistemicKripke.truthSet N.kripke (.atom q) := ⟨p0, hp0q⟩
    let u2 : EpistemicKripke.truthSet N.kripke (.atom q) := ⟨p2, hp2q⟩
    have hu0 : EpistemicKripke.Satisfies
        (N.kripke.restrict (EpistemicKripke.truthSet N.kripke (.atom q))) u0
        (BoolFormula.topOf q).toFormula :=
      EpistemicKripke.satisfies_topOf _ u0 q
    have hu2 : EpistemicKripke.Satisfies
        (N.kripke.restrict (EpistemicKripke.truthSet N.kripke (.atom q))) u2
        (BoolFormula.topOf q).toFormula :=
      EpistemicKripke.satisfies_topOf _ u2 q
    have hp2_in_p : p2 ∈ N.kripke.val p :=
      hsat hp0q (.topOf q) hu0 ⟨u2, hu2⟩ hrel02
    exact h2notp_proj (hp2 ▸ (hNval p2 p).mp hp2_in_p)
  have hequiv_rel02 : (phiProjEquivModel φ fresh M).kripke.Rel a₀
      (projPoint φ fresh M 0) (projPoint φ fresh M 2) :=
    Relation.EqvGen.trans _ (projPoint φ fresh M 1) _
      (Relation.EqvGen.rel _ _ ⟨0, 1, by simp [M], rfl, rfl⟩)
      (Relation.EqvGen.rel _ _ ⟨3, 2, by simp [M], hproj13.symm, rfl⟩)
  have hfilt_rel02 : (phiProjFiltModel φ fresh M).kripke.Rel a₀
      (projPoint φ fresh M 0) (projPoint φ fresh M 2) := by
    intro ψ hk
    have hk_cases : ψ = .atom p ∨ ψ = .neg (.atom p) := Or.symm (by
      simpa [φ, AanfFormula.know_notMem_closure_atom, AanfFormula.know_mem_closure_annBox,
        AanfFormula.know_mem_closure_know, closure_atom_eq] using hk)
    rcases hk_cases with rfl | rfl
    · change .know a₀ (.atom p) ∈ projWorld φ fresh M 0 ↔
        .know a₀ (.atom p) ∈ projWorld φ fresh M 2
      rw [mem_projWorld_closure_iff φ fresh M 0 hk,
        mem_projWorld_closure_iff φ fresh M 2 hk, toFormula_know_eq]
      have h0 : ¬ EpistemicKripke.Satisfies M 0 (.know a₀ (.atom p)) := fun h ↦ by
        rw [EpistemicKripke.satisfies_know] at h
        have h1 : (1 : Fin 5) ∈ M.val p := h 1 (by simp [M])
        simp [M] at h1
      have h2 : ¬ EpistemicKripke.Satisfies M 2 (.know a₀ (.atom p)) := fun h ↦ by
        rw [EpistemicKripke.satisfies_know] at h
        have h2' : (2 : Fin 5) ∈ M.val p := h 2 (M.rel_refl a₀ 2)
        simp [M] at h2'
      exact iff_of_false h0 h2
    · change .know a₀ (.neg (.atom p)) ∈ projWorld φ fresh M 0 ↔
        .know a₀ (.neg (.atom p)) ∈ projWorld φ fresh M 2
      rw [mem_projWorld_closure_iff φ fresh M 0 hk,
        mem_projWorld_closure_iff φ fresh M 2 hk, toFormula_know_eq, toFormula_neg_eq]
      have h0 : ¬ EpistemicKripke.Satisfies M 0 (.know a₀ (.neg (.atom p))) := fun h ↦ by
        rw [EpistemicKripke.satisfies_know] at h
        have h0' := h 0 (M.rel_refl a₀ 0)
        rw [EpistemicKripke.satisfies_neg] at h0'
        exact h0' (show (0 : Fin 5) ∈ M.val p by simp [M])
      have h2 : ¬ EpistemicKripke.Satisfies M 2 (.know a₀ (.neg (.atom p))) := fun h ↦ by
        rw [EpistemicKripke.satisfies_know] at h
        have h4 := h 4 (by simp [M])
        rw [EpistemicKripke.satisfies_neg] at h4
        exact h4 (show (4 : Fin 5) ∈ M.val p by simp [M])
      exact iff_of_false h0 h2
  exact ⟨φ, fresh, M, φ.self_mem_closure, hM0,
    hrefute_of_rel (phiProjEquivModel φ fresh M) rfl (fun _ _ ↦ Iff.rfl) _ _ rfl rfl hequiv_rel02,
    hrefute_of_rel (phiProjFiltModel φ fresh M) rfl (fun _ _ ↦ Iff.rfl) _ _ rfl rfl hfilt_rel02⟩

private def ceInner (a b : A) (p : P) : AanfFormula A P :=
  (AanfFormula.know a (.atom p)).and (.neg (.know b (.know a (.atom p))))

private def ceBoxPart (a b : A) (p : P) : AanfFormula A P :=
  .annBox (.topOf p) (ceInner a b p).neg

private def ceFormula (a b : A) (p : P) : AanfFormula A P :=
  (AanfFormula.know b (.atom p)).and
    ((AanfFormula.know b (.neg (.know a (.atom p)))).and (.neg (ceBoxPart a b p)))

private lemma ceFormula_know_a_mem_closure_iff [DecidableEq A] [DecidableEq P]
    {a b : A} (hab : a ≠ b) (p : P) (ψ : AanfFormula A P) :
    .know a ψ ∈ (ceFormula a b p).closure ↔ ψ = .atom p ∨ ψ = .neg (.atom p) := by
  simp only [ceFormula, ceBoxPart, ceInner, AanfFormula.know_mem_closure_neg,
    AanfFormula.know_mem_closure_and, AanfFormula.know_mem_closure_annBox,
    AanfFormula.know_mem_closure_know, AanfFormula.know_notMem_closure_topOf,
    closure_atom_eq, hab, false_and, true_and, or_false, false_or, reduceCtorEq,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma ceFormula_satisfiable {a b : A} (hab : a ≠ b) {p q : P} (hpq : p ≠ q) :
    Formula.Satisfiable.{u, v, 0} (ceFormula a b p).toFormula := by
  classical
  let M4 : EpistemicModel A P (Fin 4) :=
    EpistemicKripke.ofEquiv
      (fun c x y ↦ if c = a then x.1 / 2 = y.1 / 2
        else if c = b then x.1 % 2 = y.1 % 2 else True)
      (fun c ↦ by
        split_ifs
        · exact ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
        · exact ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
        · exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩)
      (fun r ↦ if r = p then {(0 : Fin 4), 2} else if r = q then {(0 : Fin 4), 1} else ∅)
  refine ⟨Fin 4, M4, 0, ?_⟩
  simp only [ceFormula, ceBoxPart, ceInner, toFormula_and_eq, toFormula_know_eq,
    toFormula_neg_eq, toFormula_annBox_eq, AanfFormula.toFormula_topOf,
    EpistemicKripke.satisfies_and, EpistemicKripke.satisfies_neg]
  refine ⟨?_, ?_, ?_⟩
  · rw [EpistemicKripke.satisfies_know]
    intro u hu
    have hmod : (0 : ℕ) % 2 = u.1 % 2 := by simpa [M4, hab.symm] using hu
    change u ∈ M4.val p
    fin_cases u <;> simp [M4] at hmod ⊢
  · rw [EpistemicKripke.satisfies_know]
    intro u hu
    rw [EpistemicKripke.satisfies_neg, EpistemicKripke.satisfies_know]
    intro hkap
    have hmod : (0 : ℕ) % 2 = u.1 % 2 := by simpa [M4, hab.symm] using hu
    fin_cases u
    · have h1 : (1 : Fin 4) ∈ M4.val p := hkap 1 (by simp [M4])
      simp [M4] at h1
    · simp at hmod
    · have h3 : (3 : Fin 4) ∈ M4.val p := hkap 3 (by simp [M4])
      simp [M4] at h3
    · simp at hmod
  · intro hbox
    simp only [EpistemicKripke.satisfies_ann, EpistemicKripke.satisfies_box,
      EpistemicKripke.satisfies_neg, EpistemicKripke.satisfies_and,
      EpistemicKripke.announce_eq_restrict] at hbox
    have htop : ∀ u : Fin 4, EpistemicKripke.Satisfies M4 u (.topOf p) :=
      fun u ↦ EpistemicKripke.satisfies_topOf M4 u p
    let ψ₀ : BoolFormula P := (BoolFormula.atom p).or (.neg (.atom q))
    have hψ₀_mem : ∀ u : Fin 4,
        EpistemicKripke.Satisfies (M4.restrict (EpistemicKripke.truthSet M4 (.topOf p)))
          ⟨u, htop u⟩ ψ₀.toFormula ↔ u ≠ 1 := by
      intro u
      rw [EpistemicKripke.satisfies_boolFormula]
      simp only [ψ₀, BoolFormula.eval_or, EpistemicKripke.restrict_val]
      change (u ∈ M4.val p ∨ ¬ u ∈ M4.val q) ↔ u ≠ 1
      fin_cases u <;> simp [M4, hpq.symm]
    have h0ψ : EpistemicKripke.Satisfies
        (M4.restrict (EpistemicKripke.truthSet M4 (.topOf p))) ⟨0, htop 0⟩ ψ₀.toFormula :=
      (hψ₀_mem 0).mpr (by decide)
    apply hbox (htop 0) ψ₀ h0ψ
    refine ⟨?_, ?_⟩
    · intro w hw
      rcases w with ⟨⟨u, _⟩, huψ⟩
      have hu_ne1 : u ≠ 1 := (hψ₀_mem u).mp huψ
      have hdiv : (0 : ℕ) / 2 = u.1 / 2 := by simpa [M4] using hw
      have hu0 : u = 0 := by
        fin_cases u
        · rfl
        · exact (hu_ne1 rfl).elim
        · simp at hdiv
        · simp at hdiv
      subst hu0
      change (0 : Fin 4) ∈ M4.val p
      simp [M4]
    · simp only [EpistemicKripke.satisfies_know, not_forall]
      have h2ψ : EpistemicKripke.Satisfies
          (M4.restrict (EpistemicKripke.truthSet M4 (.topOf p))) ⟨2, htop 2⟩ ψ₀.toFormula :=
        (hψ₀_mem 2).mpr (by decide)
      have h3ψ : EpistemicKripke.Satisfies
          (M4.restrict (EpistemicKripke.truthSet M4 (.topOf p))) ⟨3, htop 3⟩ ψ₀.toFormula :=
        (hψ₀_mem 3).mpr (by decide)
      refine ⟨⟨⟨2, htop 2⟩, h2ψ⟩, by simp [M4, hab.symm], ⟨⟨3, htop 3⟩, h3ψ⟩,
        by simp [M4], ?_⟩
      change (3 : Fin 4) ∉ M4.val p
      simp [M4]

private lemma not_exists_canonicalClosureModel_ceFormula [DecidableEq A] [DecidableEq P]
    {a b : A} (hab : a ≠ b) (p : P) (fresh : FreshIndexing (ceFormula a b p)) :
    ¬ (∃ M : ClosureModel A P, IsCanonicalClosureModel (ceFormula a b p) fresh M ∧
        ∃ σ ∈ M.worlds, ceFormula a b p ∈ σ) := by
  rintro ⟨M, hcan, σ₀_set, hσ₀_mem, hφ_in⟩
  have hqd : (ceFormula a b p).quantDepth = 1 := by
    simp [ceFormula, ceBoxPart, ceInner]
  rcases (isCanonicalClosureModel_of_quantDepth_eq_one hqd fresh M).mp hcan with ⟨hM0, hM1⟩
  let σ₀ : ↥M.worlds := ⟨σ₀_set, hσ₀_mem⟩
  have hmax0 := hM0.maximal σ₀.1 σ₀.2
  have hφ_cl : ceFormula a b p ∈ (ceFormula a b p).closure := (ceFormula a b p).self_mem_closure
  rcases (hmax0.and_iff _ _ hφ_cl).mp hφ_in with ⟨hkbp_0, hrest⟩
  have hrest_cl : (AanfFormula.know b (.neg (.know a (.atom p)))).and
      (.neg (ceBoxPart a b p)) ∈ (ceFormula a b p).closure :=
    ((ceFormula a b p).mem_closure_of_and_mem hφ_cl).2
  rcases (hmax0.and_iff _ _ hrest_cl).mp hrest with ⟨hkbnkap_0, hnegbox_0⟩
  have hnegbox_cl : .neg (ceBoxPart a b p) ∈ (ceFormula a b p).closure :=
    ((ceFormula a b p).mem_closure_of_and_mem hrest_cl).2
  have hbox_cl : ceBoxPart a b p ∈ (ceFormula a b p).closure :=
    (ceFormula a b p).mem_closure_of_neg_mem hnegbox_cl
  have hbox_le1 : ceBoxPart a b p ∈ (ceFormula a b p).closureLe 1 :=
    Finset.mem_filter.mpr ⟨hbox_cl, by simp [ceBoxPart, ceInner]⟩
  have hbox_not_0 : ceBoxPart a b p ∉ σ₀.1 :=
    (hmax0.neg_iff (ceBoxPart a b p) hnegbox_cl).mp hnegbox_0
  have hex := mt (hM1 (.topOf p) (ceInner a b p).neg hbox_le1 σ₀).mpr hbox_not_0
  push Not at hex
  rcases hex with ⟨ψ₀, _, hαψ, N, hN0, τ₀, hbis, hinner_neg_not⟩
  have hinner_neg_cl : (ceInner a b p).neg ∈ (ceFormula a b p).closure :=
    ((ceFormula a b p).mem_closure_of_annBox_mem hbox_cl).2
  have hinner_in_τ : ceInner a b p ∈ τ₀.1 := by
    by_contra hni
    exact hinner_neg_not (((hN0.maximal τ₀.1 τ₀.2).neg_iff (ceInner a b p) hinner_neg_cl).mpr hni)
  have hinner_cl : ceInner a b p ∈ (ceFormula a b p).closure :=
    (ceFormula a b p).mem_closure_of_neg_mem hinner_neg_cl
  have hN_sat : EpistemicKripke.Satisfies N.kripke τ₀ (ceInner a b p).toFormula :=
    (zeroClosureModel_satisfies_iff hN0 hinner_cl (by simp [ceInner]) τ₀).mpr hinner_in_τ
  have hM'_sat : EpistemicKripke.Satisfies
      (EpistemicKripke.announce M.kripke ((AanfFormula.topOf p).toFormula.and ψ₀.toFormula))
      ⟨σ₀, hαψ⟩ (ceInner a b p).toFormula :=
    ((EpistemicKripke.Bisimilar.satisfies_iff hbis) (ceInner a b p).toFormula).mp hN_sat
  simp only [ceInner, toFormula_and_eq, toFormula_know_eq, toFormula_neg_eq,
    EpistemicKripke.satisfies_and, EpistemicKripke.satisfies_neg,
    EpistemicKripke.satisfies_know, not_forall, EpistemicKripke.announce_eq_restrict] at hM'_sat
  rcases hM'_sat with ⟨hka_0, ⟨σ₁, hσ₁_surv⟩, hb_01, ⟨σ₂, hσ₂_surv⟩, ha_12, hσ₂_notp⟩
  have hkbp_cl : .know b (.atom p) ∈ (ceFormula a b p).closure :=
    ((ceFormula a b p).mem_closure_of_and_mem hφ_cl).1
  have hkbnkap_cl : .know b (.neg (.know a (.atom p))) ∈ (ceFormula a b p).closure :=
    ((ceFormula a b p).mem_closure_of_and_mem hrest_cl).1
  have hkbp_1 : .know b (.atom p) ∈ σ₁.1 :=
    ((hM0.rel_iff b σ₀ σ₁).mp hb_01 _ hkbp_cl).mp hkbp_0
  have hkbnkap_1 : .know b (.neg (.know a (.atom p))) ∈ σ₁.1 :=
    ((hM0.rel_iff b σ₀ σ₁).mp hb_01 _ hkbnkap_cl).mp hkbnkap_0
  have hmax1 := hM0.maximal σ₁.1 σ₁.2
  have hp_0 : .atom p ∈ σ₀.1 := hmax0.know_refl b (.atom p) hkbp_cl hkbp_0
  have hnkap_0 : .neg (.know a (.atom p)) ∈ σ₀.1 :=
    hmax0.know_refl b _ hkbnkap_cl hkbnkap_0
  have hp_1 : .atom p ∈ σ₁.1 := hmax1.know_refl b (.atom p) hkbp_cl hkbp_1
  have hnkap_1 : .neg (.know a (.atom p)) ∈ σ₁.1 :=
    hmax1.know_refl b _ hkbnkap_cl hkbnkap_1
  have hnkap_cl : .neg (.know a (.atom p)) ∈ (ceFormula a b p).closure :=
    (ceFormula a b p).mem_closure_of_know_mem hkbnkap_cl
  have hp_cl : .atom p ∈ (ceFormula a b p).closure :=
    (ceFormula a b p).mem_closure_of_know_mem hkbp_cl
  have hnp_cl : .neg (.atom p) ∈ (ceFormula a b p).closure :=
    (ceFormula a b p).neg_mem_closure_of_mem_of_forall_ne_neg hp_cl fun _ ↦ by simp
  have hkap_not_0 : .know a (.atom p) ∉ σ₀.1 :=
    (hmax0.neg_iff _ hnkap_cl).mp hnkap_0
  have hkap_not_1 : .know a (.atom p) ∉ σ₁.1 :=
    (hmax1.neg_iff _ hnkap_cl).mp hnkap_1
  have hkanp_cl : .know a (.neg (.atom p)) ∈ (ceFormula a b p).closure :=
    (ceFormula_know_a_mem_closure_iff hab p (.neg (.atom p))).mpr (Or.inr rfl)
  have hkanp_not_0 : .know a (.neg (.atom p)) ∉ σ₀.1 := fun hk ↦
    ((hmax0.neg_iff (.atom p) hnp_cl).mp (hmax0.know_refl a _ hkanp_cl hk)) hp_0
  have hkanp_not_1 : .know a (.neg (.atom p)) ∉ σ₁.1 := fun hk ↦
    ((hmax1.neg_iff (.atom p) hnp_cl).mp (hmax1.know_refl a _ hkanp_cl hk)) hp_1
  have ha_01 : M.kripke.Rel a σ₀ σ₁ := by
    rw [hM0.rel_iff]
    intro ψ hk
    rcases (ceFormula_know_a_mem_closure_iff hab p ψ).mp hk with rfl | rfl
    · exact iff_of_false hkap_not_0 hkap_not_1
    · exact iff_of_false hkanp_not_0 hkanp_not_1
  have ha_02 : M.kripke.Rel a σ₀ σ₂ := M.kripke.rel_trans ha_01 ha_12
  exact hσ₂_notp (hka_0 ⟨σ₂, hσ₂_surv⟩ ha_02)

/-- Refutation of Corollary `everythingtogether` (`3bapal.tex:1297-1302`) under the intended
exclusive-or reading of `def:sigma`: for `Φ_ce = K_b p ∧ K_b ¬K_a p ∧ ¬[p → p]□¬(K_a p ∧
¬K_b K_a p)`, `Φ_ce` is satisfiable in BAPAL (on a 4-world S5 square), yet no canonical closure
model `M ∈ C(Φ_ce)` has any world `σ ∈ M.worlds` containing `Φ_ce`. -/
theorem not_satisfiable_iff_exists_canonicalClosureModel
    [Nontrivial A] [DecidableEq A] [Infinite P] [DecidableEq P] :
    ∃ (φ : AanfFormula A P) (fresh : FreshIndexing φ),
      φ ∈ φ.closure ∧
      Formula.Satisfiable.{u, v, 0} φ.toFormula ∧
      ¬ (∃ M : ClosureModel A P, IsCanonicalClosureModel φ fresh M ∧
          ∃ σ ∈ M.worlds, φ ∈ σ) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  obtain ⟨p, q, hpq⟩ := exists_pair_ne_of_infinite (P := P)
  rcases nonempty_freshIndexing (ceFormula a b p) with ⟨fresh⟩
  exact ⟨ceFormula a b p, fresh, (ceFormula a b p).self_mem_closure,
    ceFormula_satisfiable hab hpq, not_exists_canonicalClosureModel_ceFormula hab p fresh⟩

/-- Refutation of Corollary `everythingtogether` under the literal inclusive-or reading of
Definition `def:sigma`: `φ = p ∧ ¬p` is unsatisfiable (`D(φ) = 0`), yet `σ = cl(φ)` forms a 1-state
inclusive closure model with `φ ∈ σ`. -/
theorem not_satisfiable_iff_exists_inclusiveClosureModel
    [DecidableEq A] [Infinite P] [DecidableEq P] :
    ∃ (φ : AanfFormula A P) (fresh : FreshIndexing φ),
      φ.quantDepth = 0 ∧
      φ ∈ φ.closure ∧
      ¬ Formula.Satisfiable.{u, v, 0} φ.toFormula ∧
      (∃ M : ClosureModel A P, IsCanonicalClosureModelInclusive φ fresh M ∧
        ∃ σ ∈ M.worlds, φ ∈ σ) := by
  classical
  obtain ⟨p, _⟩ := Infinite.exists_notMem_finset (∅ : Finset P)
  let φ : AanfFormula A P := (AanfFormula.atom p).and (.neg (.atom p))
  rcases nonempty_freshIndexing φ with ⟨fresh⟩
  refine ⟨φ, fresh, rfl, φ.self_mem_closure, ?_, ?_⟩
  · rintro ⟨S, M, s, hsat⟩
    simp only [φ, toFormula_and_eq, toFormula_neg_eq, EpistemicKripke.satisfies_and,
      EpistemicKripke.satisfies_neg] at hsat
    exact hsat.2 hsat.1
  · let M : ClosureModel A P :=
      { worlds := {φ.closure}
        kripke := EpistemicKripke.ofEquiv
          (fun _ _ _ ↦ True)
          (fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩)
          (fun r ↦ if r = p then Set.univ else ∅) }
    refine ⟨M, ⟨?_, ?_, ?_, ?_, ?_⟩, φ.closure, rfl, φ.self_mem_closure⟩
    · rintro _ rfl
      exact ⟨closure_subset_extClosure φ fresh, fun _ hneg ↦ Or.inr hneg,
        fun _ _ hand ↦ ⟨fun _ ↦ φ.mem_closure_of_and_mem hand, fun _ ↦ hand⟩,
        fun a _ hknow _ ↦ φ.mem_closure_of_know_mem hknow⟩
    · intro a σ τ
      have hσ : σ.1 = φ.closure := σ.2
      have hτ : τ.1 = φ.closure := τ.2
      rw [hσ, hτ]
      simp [M]
    · intro a σ ψ hk; simp [φ] at hk
    · intro r _ σ
      have hσ : σ.1 = φ.closure := σ.2
      rw [hσ]
      by_cases hrp : r = p
      · subst hrp
        exact iff_of_true
          (by change σ ∈ if r = r then Set.univ else ∅; rw [ite_eq_left rfl]; trivial)
          (by simp [φ])
      · exact iff_of_false
          (fun h ↦ by change σ ∈ if r =
            p then Set.univ else ∅ at h; rw [ite_eq_right hrp] at h; exact h)
          (by simp [φ, hrp])
    · intro r hr
      simp [M, show r ≠ p from fun h ↦ hr (vars_subset_extVars φ fresh (by subst h; simp [φ]))]

/-- Standing-hypothesis non-vacuity witness for all Section 5 results (`Bool` and `ℕ`). -/
theorem decidability_standing_hypotheses_nonvacuous :
    Countable Bool ∧ Nontrivial Bool ∧ Countable ℕ ∧ Infinite ℕ :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end PhiProjectionAndRefutations

end Papers.arxiv_1712_05310
