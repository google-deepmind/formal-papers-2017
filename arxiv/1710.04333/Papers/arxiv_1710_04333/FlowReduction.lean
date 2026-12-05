module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Koehler, "Modular decomposition of
   transitive graphs and transitively orienting their complements", arXiv:1710.04333 (v1),
   https://arxiv.org/abs/1710.04333. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_04333.Defs

/-!
# Sequential and Parallel Flow Confluence and Elimination of Prime-Free Modules

Formalization of Section 3 of `arXiv:1710.04333v1`: disjointness and `tcl G` modular soundness of
`seqFlow`/`parFlow`; quotient coherence (`reducedDigraphMergeIso`), preservation of `IsAcyclic` and
`IsTransitivelyReduced`, modular partition `classPart`, and `tcl` commutation; one-step diamond,
local confluence, termination, confluence, and normal-form existence/uniqueness; and elimination of
all prime-free modules of `tcl G` with single-vertex and single-prime-root corollaries.

## Source correspondence
- Section 3 (`\label{S:reduction}`, `md_transitive.tex:592-602`): `isModule_tcl_of_parFlow`,
  `isParallelModule_tcl_of_parFlow`, `isModule_tcl_of_seqFlow`, `isOrderedModule_tcl_of_seqFlow`,
  `reducedDigraphMergeIso`, `isModularPartition_tcl_classPart`,
  `tcl_reducedDigraph_eq_modularQuotient`, `tcl_reducedDigraph_eq_reducedDigraph_tcl`.
- Lemma 1 (`\label{L:flow-rules}`, `md_transitive.tex:684-692`): `not_parFlow_left_of_seqFlow`,
  `not_parFlow_right_of_seqFlow`, `not_exists_parFlow_of_seqFlow`.
- Theorem 2 (`md_transitive.tex:697-705`): `exists_reflGen_flowStep_diamond`,
  `isLocallyConfluent_flowStep`, `isTerminating_flowStep`, `isConfluent_flowStep_of_finite`,
  `isConfluent_flowStep`, `flowNormalForm_exists`, `flowNormalForm_unique`.
- Theorem 3 & corollaries (`md_transitive.tex:715-743`): `anc_sdiff_pair_eq_of_isModule_tcl`,
  `desc_sdiff_pair_eq_of_isModule_tcl`, `no_pair_module_tcl_of_isNormalForm`,
  `exists_pair_isModule_of_isPrimeFree`, `flowNormalForm_eliminates_primeFreeModule`,
  `subsingleton_quotient_of_isPrimeFree_tcl`, `unique_quotient_of_isPrimeFree_tcl`,
  `normalForm_rel_iff_same_root_child`,
  `tcl_reducedDigraph_iso_childQuotient_univ_of_single_prime_root`.
-/

public section
namespace Papers.arxiv_1710_04333
open Digraph Function Relation

/-! ### 1. Disjointness and Modular Soundness of Sequential and Parallel Flow Rules -/

section FlowRulesAndSoundness
variable {V : Type*} {G : Digraph V}

private lemma seqFlow.eq_right {a b c : V} (h₁ : seqFlow G a b) (h₂ : seqFlow G a c) : b = c :=
  ((seqFlow_iff_forall.mp h₁).1 c |>.mp h₂.adj).symm
private lemma seqFlow.eq_left {a b c : V} (h₁ : seqFlow G a c) (h₂ : seqFlow G b c) : a = b :=
  (seqFlow_iff_forall.mp h₂).2 a |>.mp h₁.adj
private lemma parFlow.not_adj_of_isLoopless (hG : G.IsLoopless) {a b : V} (h : parFlow G a b) :
    ¬ G.Adj a b := fun hab ↦
  hG b (by change b ∈ G.outNeighborSet b; rw [← (parFlow_iff.mp h).2.2]; exact hab)

/-- Under `seqFlow G a b`, no vertex `x` satisfies `parFlow G a x`. -/
theorem not_parFlow_left_of_seqFlow {a b x : V} (hseq : seqFlow G a b) : ¬ parFlow G a x := by
  intro hpar; rcases seqFlow_iff.mp hseq with ⟨ha, hb⟩; rcases parFlow_iff.mp hpar with ⟨hne, -, ho⟩
  have hxb : x ∈ G.inNeighborSet b := by change b ∈ G.outNeighborSet x; rw [← ho, ha]; rfl
  rw [hb, Set.mem_singleton_iff] at hxb; exact hne hxb.symm
/-- Under `seqFlow G a b`, no vertex `x` satisfies `parFlow G b x`. -/
theorem not_parFlow_right_of_seqFlow {a b x : V} (hseq : seqFlow G a b) : ¬ parFlow G b x := by
  intro hpar; rcases seqFlow_iff.mp hseq with ⟨ha, hb⟩; rcases parFlow_iff.mp hpar with ⟨hne, hi, -⟩
  have hax : x ∈ G.outNeighborSet a := by change a ∈ G.inNeighborSet x; rw [← hi, hb]; rfl
  rw [ha, Set.mem_singleton_iff] at hax; exact hne hax.symm
/-- Under `seqFlow G a b`, no vertex `x` satisfies `parFlow G a x` or `parFlow G b x`. -/
theorem not_exists_parFlow_of_seqFlow {a b : V} (hseq : seqFlow G a b) :
    ¬ ∃ x : V, parFlow G a x ∨ parFlow G b x := fun ⟨_, h⟩ ↦
  h.elim (not_parFlow_left_of_seqFlow hseq) (not_parFlow_right_of_seqFlow hseq)

private lemma childQuotient_pair_data {D : Digraph V} {a b : V} (hab : a ≠ b) :
    ∃ ca cb : D.ChildModule {a, b}, ca ≠ cb ∧ (∀ c, c = ca ∨ c = cb) ∧
      ((D.childQuotient {a, b}).Adj ca cb ↔ D.Adj a b) ∧
      ((D.childQuotient {a, b}).Adj cb ca ↔ D.Adj b a) := by
  have hs : ∀ {x y : V} {K : Set V}, K ⊂ {x, y} → x ∈ K → K = {x} := fun {x _ K} hK hx ↦
    Set.Subset.antisymm (fun w hw ↦ (hK.subset hw).resolve_right fun hwy ↦
      hK.not_subset (Set.pair_subset hx (hwy ▸ hw))) (Set.singleton_subset_iff.mpr hx)
  have hsub : ∀ {u v : V} {K : Set V}, K ⊂ {u, v} → K.Nonempty → K = {u} ∨ K = {v} := by
    intro u v K hK ⟨z, hz⟩; rcases hK.subset hz with rfl | rfl
    exacts [.inl (hs hK hz), .inr (hs (Set.pair_comm u z ▸ hK) hz)]
  have hmk : ∀ {u v : V}, u ≠ v → D.IsChildModule {u, v} {u} := fun huv ↦
    isChildModule_iff.mpr (maximal_subset_iff'.mpr ⟨⟨Set.ssubset_iff_subset_ne.mpr
      ⟨by simp, fun h ↦ huv (Set.mem_singleton_iff.mp (by rw [h]; exact .inr rfl)).symm⟩,
      D.isStrongModule_singleton _⟩, fun K ⟨hKs, hKstr⟩ huK ↦ by
      rcases hsub hKs hKstr.nonempty with rfl | rfl; exacts [Set.Subset.rfl, (huv (huK rfl)).elim]⟩)
  let ca : D.ChildModule {a, b} := ⟨{a}, hmk hab⟩
  let cb : D.ChildModule {a, b} := ⟨{b}, Set.pair_comm b a ▸ hmk hab.symm⟩
  have hne : ca ≠ cb := fun e ↦ hab (Set.singleton_eq_singleton_iff.mp (congrArg Subtype.val e))
  have hadj : ∀ {u v} (cu cv : D.ChildModule {a, b}), cu.1 = {u} → cv.1 = {v} → cu ≠ cv →
      ((D.childQuotient {a, b}).Adj cu cv ↔ D.Adj u v) := fun cu cv hu hv h ↦
    (childQuotient_adj_iff_forall h).trans ⟨fun f ↦ f _ (hu ▸ rfl) _ (hv ▸ rfl),
      fun huv x hx y hy ↦ by
        rcases Set.mem_singleton_iff.mp (hu ▸ hx) with rfl
        rcases Set.mem_singleton_iff.mp (hv ▸ hy) with rfl; exact huv⟩
  exact ⟨ca, cb, hne, fun c ↦ (hsub c.2.ssubset c.2.nonempty).imp Subtype.ext Subtype.ext,
    hadj ca cb rfl rfl hne, hadj cb ca rfl rfl hne.symm⟩

private lemma isModule_pair_tcl_of_transGen {a b : V} (htr : ∀ x : V, x ≠ a → x ≠ b →
    (TransGen G.Adj x a ↔ TransGen G.Adj x b) ∧ (TransGen G.Adj a x ↔ TransGen G.Adj b x)) :
    (tcl G).IsModule {a, b} := by
  refine isModule_iff.mpr fun x hx u v hu hv ↦ ?_
  have hxa : x ≠ a := fun h ↦ hx (h ▸ .inl rfl); have hxb : x ≠ b := fun h ↦ hx (h ▸ .inr rfl)
  have h1 : (tcl G).Adj x a ↔ (tcl G).Adj x b := by
    simpa only [tcl_adj_iff_of_ne G hxa, tcl_adj_iff_of_ne G hxb] using (htr x hxa hxb).1
  have h2 : (tcl G).Adj a x ↔ (tcl G).Adj b x := by
    simpa only [tcl_adj_iff_of_ne G hxa.symm, tcl_adj_iff_of_ne G hxb.symm] using (htr x hxa hxb).2
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp only [h1, h2, and_self]

/-- Any pair `a, b` satisfying `parFlow G a b` forms a module of `tcl G`. -/
theorem isModule_tcl_of_parFlow {a b : V} (h : parFlow G a b) : (tcl G).IsModule {a, b} := by
  rcases parFlow_iff.mp h with ⟨-, hin, hout⟩
  refine isModule_pair_tcl_of_transGen fun _ _ _ ↦ ⟨?_, ?_⟩
  · rw [TransGen.tail'_iff, TransGen.tail'_iff]; exact exists_congr fun w ↦ and_congr_right
      fun _ ↦ by simpa only [mem_inNeighborSet_iff] using Set.ext_iff.mp hin w
  · rw [TransGen.head'_iff, TransGen.head'_iff]; exact exists_congr fun w ↦ and_congr_left
      fun _ ↦ by simpa only [mem_outNeighborSet_iff] using Set.ext_iff.mp hout w
/-- On an acyclic digraph `G`, any pair with `parFlow G a b` forms a parallel module of `tcl G`. -/
theorem isParallelModule_tcl_of_parFlow (hG : G.IsAcyclic) {a b : V} (h : parFlow G a b) :
    IsParallelModule (tcl G) {a, b} := by
  have hab := (parFlow_iff.mp h).1
  have hn : ∀ {u v}, parFlow G u v → ¬ (tcl G).Adj u v := fun hp ht ↦ by
    obtain ⟨w, huw, hwv⟩ := TransGen.head'_iff.mp ((IsAcyclic.tcl_adj_iff hG _ _).mp ht)
    exact hG.not_transGen_self _ (TransGen.head'_iff.mpr
      ⟨w, by change w ∈ G.outNeighborSet _; rw [← (parFlow_iff.mp hp).2.2]; exact huw, hwv⟩)
  obtain ⟨ca, cb, hne, hcases, hab_iff, hba_iff⟩ := childQuotient_pair_data (D := tcl G) hab
  refine isParallelModule_iff.mpr ⟨⟨a, by simp, b, by simp, hab⟩, isModule_tcl_of_parFlow h,
    isParallelQuotient_iff.mpr ⟨⟨ca, cb, hne⟩, fun c₁ c₂ hadj ↦ ?_⟩⟩
  rcases hcases c₁ with rfl | rfl <;> rcases hcases c₂ with rfl | rfl
  exacts [isLoopless_childQuotient _ _ _ hadj, hn h (hab_iff.mp hadj),
    hn h.symm (hba_iff.mp hadj), isLoopless_childQuotient _ _ _ hadj]
/-- Any pair `a, b` satisfying `seqFlow G a b` forms a module of `tcl G`. -/
theorem isModule_tcl_of_seqFlow {a b : V} (h : seqFlow G a b) : (tcl G).IsModule {a, b} := by
  rcases seqFlow_iff_forall.mp h with ⟨hout, hin⟩
  refine isModule_pair_tcl_of_transGen fun x hxa hxb ↦
    ⟨⟨(·.tail h.adj), fun h' ↦ ?_⟩, ⟨fun h' ↦ ?_, .head h.adj⟩⟩
  · obtain ⟨w, hxw, hwb⟩ := TransGen.tail'_iff.mp h'; rw [(hin w).mp hwb] at hxw
    exact (hxw.cases_head.resolve_left hxa).elim fun z hz ↦ TransGen.head'_iff.mpr ⟨z, hz.1, hz.2⟩
  · obtain ⟨w, haw, hwx⟩ := TransGen.head'_iff.mp h'; rw [(hout w).mp haw] at hwx
    exact (hwx.cases_head.resolve_left hxb.symm).elim fun z hz ↦
      TransGen.head'_iff.mpr ⟨z, hz.1, hz.2⟩
/-- On an acyclic digraph `G`, any pair with `seqFlow G a b` forms an ordered module of `tcl G`. -/
theorem isOrderedModule_tcl_of_seqFlow (hG : G.IsAcyclic) {a b : V} (h : seqFlow G a b) :
    IsOrderedModule (tcl G) {a, b} := by
  have hab := h.ne_of_isLoopless hG.isLoopless
  obtain ⟨ca, cb, hcab, hcases, hab_iff, hba_iff⟩ := childQuotient_pair_data (D := tcl G) hab
  have hadj := hab_iff.mpr (le_tcl G h.adj)
  have hnadj : ¬ ((tcl G).childQuotient {a, b}).Adj cb ca := fun hba ↦
    (isAcyclic_tcl_iff.mpr hG).isOriented.not_adj_symm (le_tcl G h.adj) (hba_iff.mp hba)
  refine isOrderedModule_iff.mpr ⟨⟨a, by simp, b, by simp, hab⟩, isModule_tcl_of_seqFlow h,
    isOrderedQuotient_iff.mpr ⟨⟨ca, cb, hcab⟩, isTournament_iff_isLoopless_and_forall_ne.mpr
      ⟨isLoopless_childQuotient _ _, fun c₁ c₂ hne ↦ ?_⟩,
      isTransitive_iff.mpr fun c₁ c₂ c₃ _ _ ↦ ?_⟩⟩
  · rcases hcases c₁ with rfl | rfl <;> rcases hcases c₂ with rfl | rfl
    exacts [(hne rfl).elim, iff_of_true hadj hnadj,
      iff_of_false hnadj (not_not.mpr hadj), (hne rfl).elim]
  · rcases hcases c₁ with rfl | rfl <;> rcases hcases c₂ with rfl | rfl <;>
      rcases hcases c₃ with rfl | rfl
    all_goals first | exact (isLoopless_childQuotient _ _ _ ‹_›).elim | exact (hnadj ‹_›).elim
end FlowRulesAndSoundness

/-! ### 2. Quotient Coherence and Multi-Step Flow Invariants -/

section QuotientCoherenceAndInvariants
variable {V : Type*} {G : Digraph V} {s : Setoid V}

private abbrev qmk (t : Setoid V) (v : V) : Quotient t := @Quotient.mk V t v
private lemma qrep {t : Setoid V} (q : Quotient t) : ∃ v : V, qmk t v = q :=
  @Quotient.exists_rep V t q
private abbrev rdig := @reducedDigraph
private abbrev mcls := @mergeClasses
/-- Canonical coarsening map from `Quotient s` onto `Quotient (mergeClasses s x y)`. -/
def mergeQuotientMap (s : Setoid V) (x y : Quotient s) :
    Quotient s → Quotient (mergeClasses s x y) :=
  Quotient.lift (qmk (mcls s x y)) fun _ _ h ↦ @Quotient.sound V (mcls s x y) _ _
    (mergeClasses_rel.mpr (.inl (@Quotient.sound V s _ _ h)))
private abbrev qmap := @mergeQuotientMap
private lemma qmap_mk (t : Setoid V) (x y : Quotient t) (v : V) :
    mergeQuotientMap t x y (qmk t v) = qmk (mcls t x y) v := by rfl
private lemma qmap_surj (t : Setoid V) (x y : Quotient t) : Surjective (qmap t x y) :=
  fun q ↦ let ⟨v, hv⟩ := qrep q; ⟨qmk t v, hv⟩
private lemma qmap_eq_iff {x y a b : Quotient s} :
    qmap s x y a = qmap s x y b ↔ a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  obtain ⟨u, rfl⟩ := qrep a; obtain ⟨v, rfl⟩ := qrep b
  simpa only [qmap, qmap_mk, @Quotient.eq V (mcls s x y)] using mergeClasses_rel
private lemma qmap_same (t : Setoid V) (x y : Quotient t) :
    mergeQuotientMap t x y x = mergeQuotientMap t x y y := qmap_eq_iff.mpr (.inr (.inl ⟨rfl, rfl⟩))
private lemma qmap_inj {x y z w : Quotient s} (hzx : z ≠ x) (hzy : z ≠ y) :
    qmap s x y z = qmap s x y w ↔ z = w :=
  qmap_eq_iff.trans ⟨fun h ↦ h.elim id fun h' ↦
    h'.elim (fun h1 ↦ (hzx h1.1).elim) (fun h2 ↦ (hzy h2.1).elim), .inl⟩
private lemma qmap_ne_iff {x y z : Quotient s} : qmap s x y z ≠ qmap s x y x ↔ z ≠ x ∧ z ≠ y :=
  ⟨fun h ↦ ⟨fun h1 ↦ h (h1 ▸ rfl), fun h2 ↦ h (h2 ▸ (qmap_same s x y).symm)⟩,
    fun ⟨h1, h2⟩ h ↦ h1 ((qmap_inj h1 h2).mp h)⟩
/-- The underlying vertex equivalence class `{v : V | Quotient.mk s v = c}` of `c : Quotient s`. -/
def classPart (s : Setoid V) (c : Quotient s) : Set V := {v : V | @Quotient.mk V s v = c}
/-- Definitional unfolding of `classPart`. -/
lemma classPart_def (s : Setoid V) (c : Quotient s) :
    classPart s c = {v : V | @Quotient.mk V s v = c} := by rfl
/-- Membership in `classPart s c`. -/
@[simp, grind =] theorem mem_classPart_iff {c : Quotient s} {v : V} :
    v ∈ classPart s c ↔ @Quotient.mk V s v = c := by rfl

private lemma rdig_merge_adj_iff {x y a b : Quotient s} :
    (rdig G (mcls s x y)).Adj (qmap s x y a) (qmap s x y b) ↔ qmap s x y a ≠ qmap s x y b ∧
      ∃ a' b', qmap s x y a' = qmap s x y a ∧ qmap s x y b' = qmap s x y b ∧
        (rdig G s).Adj a' b' := by
  rw [rdig, reducedDigraph_adj]
  refine ⟨fun ⟨⟨u, v, hu, hv, huv⟩, hne⟩ ↦ ⟨hne, qmk s u, qmk s v, hu, hv, reducedDigraph_adj.mpr
    ⟨⟨u, v, rfl, rfl, huv⟩, fun hab ↦ hne (hu.symm.trans ((congrArg (qmap s x y) hab).trans hv))⟩⟩,
    fun ⟨hne, a', b', ha', hb', hadj⟩ ↦ ⟨?_, hne⟩⟩
  obtain ⟨u, v, rfl, rfl, huv⟩ := (reducedDigraph_adj.mp hadj).1; exact ⟨u, v, ha', hb', huv⟩
/-- Canonical digraph isomorphism identifying `reducedDigraph G (mergeClasses s x y)` with the
reduced quotient of `reducedDigraph G s` by `Setoid.ker (mergeQuotientMap s x y)`. -/
def reducedDigraphMergeIso (G : Digraph V) (s : Setoid V) (x y : Quotient s) :
    (reducedDigraph (reducedDigraph G s) (Setoid.ker (mergeQuotientMap s x y))).Iso
      (reducedDigraph G (mergeClasses s x y)) where
  toFun := Quotient.lift (qmap s x y) fun _ _ h ↦ h
  invFun := @Quotient.lift V _ (mcls s x y) (fun v ↦ qmk (Setoid.ker (qmap s x y)) (qmk s v))
    fun u v h ↦ @Quotient.sound _ (Setoid.ker (qmap s x y)) _ _
      (@Quotient.sound V (mcls s x y) u v h)
  left_inv q := by obtain ⟨a, rfl⟩ := qrep q; obtain ⟨_, rfl⟩ := qrep a; rfl
  right_inv q := by obtain ⟨_, rfl⟩ := qrep q; rfl
  map_rel_iff' := fun {q₁ q₂} ↦ by
    let ks := Setoid.ker (qmap s x y); obtain ⟨a, rfl⟩ := qrep q₁; obtain ⟨b, rfl⟩ := qrep q₂
    change (rdig G (mcls s x y)).Adj (qmap s x y a) (qmap s x y b) ↔ _
    rw [rdig_merge_adj_iff, reducedDigraph_adj]
    exact ⟨fun ⟨hne, a', b', ha', hb', h⟩ ↦ ⟨⟨a', b', @Quotient.sound _ ks _ _ ha',
        @Quotient.sound _ ks _ _ hb', h⟩, fun e ↦ hne (@Quotient.exact _ ks _ _ e)⟩,
      fun ⟨⟨a', b', ha', hb', h⟩, hne⟩ ↦ ⟨fun e ↦ hne (@Quotient.sound _ ks _ _ e),
        a', b', @Quotient.exact _ ks _ _ ha', @Quotient.exact _ ks _ _ hb', h⟩⟩

private noncomputable def outRep (x y a : Quotient s) : Quotient s :=
  @ite _ (a = x) (Classical.propDecidable _) y a
private noncomputable def inRep (x y b : Quotient s) : Quotient s :=
  @ite _ (b = y) (Classical.propDecidable _) x b
private lemma qmap_outRep (x y a : Quotient s) : qmap s x y (outRep x y a) = qmap s x y a := by
  dsimp [outRep]; split_ifs with h; exacts [h ▸ (qmap_same s x y).symm, rfl]
private lemma qmap_inRep (x y b : Quotient s) : qmap s x y (inRep x y b) = qmap s x y b := by
  dsimp [inRep]; split_ifs with h; exacts [h ▸ qmap_same s x y, rfl]
private lemma outRep_eq_iff {x y z a : Quotient s} :
    outRep x y z = outRep x y a ↔ qmap s x y z = qmap s x y a :=
  ⟨fun h ↦ (qmap_outRep x y z).symm.trans ((congrArg _ h).trans (qmap_outRep x y a)),
    fun h ↦ by rcases qmap_eq_iff.mp h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [outRep]⟩
private lemma inRep_eq_iff {x y z b : Quotient s} :
    inRep x y z = inRep x y b ↔ qmap s x y z = qmap s x y b :=
  ⟨fun h ↦ (qmap_inRep x y z).symm.trans ((congrArg _ h).trans (qmap_inRep x y b)),
    fun h ↦ by rcases qmap_eq_iff.mp h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [inRep]⟩

private lemma rdig_adj_of_parFlow {x y : Quotient s} (hpar : parFlow (rdig G s) x y)
    (a b : Quotient s) :
    (rdig G (mcls s x y)).Adj (qmap s x y a) (qmap s x y b) ↔ (rdig G s).Adj a b := by
  have hsn := (parFlow_iff_sameNeighbor.mp hpar).2
  have heq_sn : ∀ {p q}, qmap s x y p = qmap s x y q → (rdig G s).SameNeighbor p q := fun hpq ↦ by
    rcases qmap_eq_iff.mp hpq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [.refl _ _, hsn, hsn.symm]
  rw [rdig_merge_adj_iff]
  refine ⟨fun ⟨_, a', b', ha', hb', hadj⟩ ↦ (sameInNeighbor_iff.mp (heq_sn hb').sameInNeighbor a).mp
    ((sameOutNeighbor_iff.mp (heq_sn ha').sameOutNeighbor b').mp hadj),
    fun hadj ↦ ⟨fun heq ↦ ?_, a, b, rfl, rfl, hadj⟩⟩
  rcases qmap_eq_iff.mp heq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [isLoopless_reducedDigraph G s a hadj,
    hpar.not_adj_of_isLoopless (isLoopless_reducedDigraph G s) hadj,
    hpar.symm.not_adj_of_isLoopless (isLoopless_reducedDigraph G s) hadj]
private lemma rdig_adj_of_flow {x y a b : Quotient s}
    (hflow : seqFlow (rdig G s) x y ∨ parFlow (rdig G s) x y) :
    (rdig G (mcls s x y)).Adj (qmap s x y a) (qmap s x y b) ↔
      qmap s x y a ≠ qmap s x y b ∧ (rdig G s).Adj (outRep x y a) (inRep x y b) := by
  rcases hflow with hseq | hpar
  · rw [rdig_merge_adj_iff]; refine ⟨fun ⟨hne, a', b', ha', hb', hadj⟩ ↦ ⟨hne, ?_⟩,
      fun ⟨hne, hadj⟩ ↦ ⟨hne, _, _, qmap_outRep x y a, qmap_inRep x y b, hadj⟩⟩
    rw [← outRep_eq_iff.mpr ha', ← inRep_eq_iff.mpr hb']
    have hne' : qmap s x y a' ≠ qmap s x y b' := by rwa [ha', hb']
    have hax : a' ≠ x := fun h ↦ hne'
      (by rw [h, ((seqFlow_iff_forall.mp hseq).1 b').mp (h ▸ hadj), qmap, qmap_same])
    have hby : b' ≠ y := fun h ↦ hne'
      (by rw [h, ((seqFlow_iff_forall.mp hseq).2 a').mp (h ▸ hadj), qmap, qmap_same])
    simpa [outRep, inRep, hax, hby] using hadj
  · rw [rdig_adj_of_parFlow hpar, ← rdig_adj_of_parFlow hpar (outRep x y a) (inRep x y b),
      qmap_outRep, qmap_inRep, rdig_adj_of_parFlow hpar]
    exact ⟨fun h ↦ ⟨fun e ↦ isLoopless_reducedDigraph G _ _
      (e ▸ (rdig_adj_of_parFlow hpar a b).mpr h), h⟩, And.right⟩

private lemma seqFlow_merge_of_flow {x y : Quotient s} (a b : Quotient s)
    (hflow : seqFlow (rdig G s) x y ∨ parFlow (rdig G s) x y) (hne : qmap s x y a ≠ qmap s x y b)
    (hseq : seqFlow (rdig G s) (outRep x y a) (inRep x y b)) :
    seqFlow (rdig G (mcls s x y)) (qmap s x y a) (qmap s x y b) := by
  rcases seqFlow_iff_forall.mp hseq with ⟨hout, hin⟩
  refine seqFlow_iff_forall.mpr ⟨fun q ↦ ?_, fun q ↦ ?_⟩ <;>
    obtain ⟨z, rfl⟩ := qmap_surj s x y q <;> rw [rdig_adj_of_flow hflow]
  · rw [hout, inRep_eq_iff]; exact ⟨And.right, fun h ↦ ⟨h ▸ hne, h⟩⟩
  · rw [hin, outRep_eq_iff]; exact ⟨And.right, fun h ↦ ⟨h.symm ▸ hne, h⟩⟩
private lemma parFlow_merge_of_flow {x y r₁ r₂ : Quotient s}
    (hflow : seqFlow (rdig G s) x y ∨ parFlow (rdig G s) x y)
    (hrr : parFlow (rdig G s) r₁ r₂) (hne : qmap s x y r₁ ≠ qmap s x y r₂) :
    parFlow (rdig G (mcls s x y)) (qmap s x y r₁) (qmap s x y r₂) := by
  have hsn := (parFlow_iff_sameNeighbor.mp hrr).2
  rw [parFlow_iff_sameNeighbor, sameNeighbor_iff, sameOutNeighbor_iff, sameInNeighbor_iff]
  rcases hflow with hseq | hpar
  · have hno : ∀ {r r'}, parFlow (rdig G s) r r' → r ≠ x ∧ r ≠ y := fun hp ↦
      ⟨fun h ↦ not_parFlow_left_of_seqFlow hseq (h ▸ hp),
        fun h ↦ not_parFlow_right_of_seqFlow hseq (h ▸ hp)⟩
    obtain ⟨hr₁x, hr₁y⟩ := hno hrr; obtain ⟨hr₂x, hr₂y⟩ := hno hrr.symm
    have hl : ∀ {r z}, r ≠ x → r ≠ y → ((rdig G (mcls s x y)).Adj (qmap s x y r) (qmap s x y z) ↔
        (rdig G s).Adj r (inRep x y z)) := fun hx hy ↦ by
      rw [rdig_adj_of_flow (.inl hseq)]; simp only [outRep, hx, ↓reduceIte]
      exact ⟨And.right, fun h ↦ ⟨fun e ↦ by
        obtain rfl := (qmap_inj hx hy).mp e; simp [inRep, hy, rdig] at h, h⟩⟩
    have hr : ∀ {r z}, r ≠ x → r ≠ y → ((rdig G (mcls s x y)).Adj (qmap s x y z) (qmap s x y r) ↔
        (rdig G s).Adj (outRep x y z) r) := fun hx hy ↦ by
      rw [rdig_adj_of_flow (.inl hseq)]; simp only [inRep, hy, ↓reduceIte]
      exact ⟨And.right, fun h ↦ ⟨fun e ↦ by
        obtain rfl := (qmap_inj hx hy).mp e.symm; simp [outRep, hx, rdig] at h, h⟩⟩
    refine ⟨hne, fun q ↦ ?_, fun q ↦ ?_⟩ <;> obtain ⟨z, rfl⟩ := qmap_surj s x y q
    · rw [hl hr₁x hr₁y, hl hr₂x hr₂y]; exact sameOutNeighbor_iff.mp hsn.sameOutNeighbor _
    · rw [hr hr₁x hr₁y, hr hr₂x hr₂y]; exact sameInNeighbor_iff.mp hsn.sameInNeighbor _
  · refine ⟨hne, fun q ↦ ?_, fun q ↦ ?_⟩ <;> obtain ⟨z, rfl⟩ := qmap_surj s x y q <;>
      rw [rdig_adj_of_parFlow hpar, rdig_adj_of_parFlow hpar]
    exacts [sameOutNeighbor_iff.mp hsn.sameOutNeighbor z,
      sameInNeighbor_iff.mp hsn.sameInNeighbor z]

private lemma transGen_of_transGen_merge {x y : Quotient s}
    (hflow : seqFlow (rdig G s) x y ∨ parFlow (rdig G s) x y) {q₁ q₂ : Quotient (mcls s x y)}
    (htr : TransGen (rdig G (mcls s x y)).Adj q₁ q₂) :
    ∀ {a b}, qmap s x y a = q₁ → qmap s x y b = q₂ → TransGen (rdig G s).Adj a b := by
  classical
  have h1 : ∀ {a b}, (rdig G (mcls s x y)).Adj (qmap s x y a) (qmap s x y b) →
      TransGen (rdig G s).Adj a b := fun {a b} hadj ↦ by
    rcases hflow with hseq | hpar
    · have h₀ := ((rdig_adj_of_flow (.inl hseq)).mp hadj).2
      have hL : TransGen (rdig G s).Adj a (inRep x y b) := by
        rcases eq_or_ne a x with rfl | hax <;> simp only [outRep, ↓reduceIte, *] at h₀
        exacts [.head hseq.adj (.single h₀), .single h₀]
      rcases eq_or_ne b y with rfl | hby <;> simp only [inRep, ↓reduceIte, *] at hL
      exacts [hL.tail hseq.adj, hL]
    · exact .single ((rdig_adj_of_parFlow hpar a b).mp hadj)
  induction htr with
  | single hs => intro a b ha hb; subst ha hb; exact h1 hs
  | @tail qm _ _ hs ih =>
    intro a c ha hc; obtain ⟨b, hb⟩ := qmap_surj s x y qm; subst ha hb hc
    exact (ih rfl rfl).trans (h1 hs)
private lemma transGen_merge_iff_of_ne {x y a b : Quotient s}
    (hflow : seqFlow (rdig G s) x y ∨ parFlow (rdig G s) x y) (hne : qmap s x y a ≠ qmap s x y b) :
    TransGen (rdig G (mcls s x y)).Adj (qmap s x y a) (qmap s x y b) ↔
      TransGen (rdig G s).Adj a b := by
  refine ⟨fun h ↦ transGen_of_transGen_merge hflow h rfl rfl, fun h ↦ ?_⟩; revert hne
  induction h with
  | single hadj => exact fun hne ↦ .single (rdig_merge_adj_iff.mpr ⟨hne, a, _, rfl, rfl, hadj⟩)
  | @tail w b _ hwb ih =>
    intro hne; by_cases haw : qmap s x y a = qmap s x y w
    · rw [haw] at hne ⊢; exact .single (rdig_merge_adj_iff.mpr ⟨hne, w, b, rfl, rfl, hwb⟩)
    · by_cases hwb' : qmap s x y w = qmap s x y b
      exacts [hwb' ▸ ih haw, (ih haw).tail (rdig_merge_adj_iff.mpr ⟨hwb', w, b, rfl, rfl, hwb⟩)]
private lemma flowStep_unpack {s' : Setoid V} (h : FlowStep G s s') :
    ∃ x y : Quotient s, x ≠ y ∧ (seqFlow (rdig G s) x y ∨ parFlow (rdig G s) x y) ∧
      s' = mcls s x y := by
  rcases flowStep_iff.mp h with hs | hp
  · rcases seqStep_iff.mp hs with ⟨x, y, hs', rfl⟩
    exact ⟨x, y, hs'.ne_of_isLoopless (isLoopless_reducedDigraph G s), .inl hs', rfl⟩
  · rcases parStep_iff.mp hp with ⟨x, y, hp', rfl⟩
    exact ⟨x, y, (parFlow_iff.mp hp').1, .inr hp', rfl⟩

/-- Every `FlowStep G` preserves acyclicity of `reducedDigraph`. -/
theorem isAcyclic_reducedDigraph_of_flowStep {s' : Setoid V}
    (hacyc : (reducedDigraph G s).IsAcyclic) (hstep : FlowStep G s s') :
    (reducedDigraph G s').IsAcyclic := by
  obtain ⟨x, y, -, hflow, rfl⟩ := flowStep_unpack hstep; refine isAcyclic_iff.mpr fun q hqq ↦ ?_
  obtain ⟨a, rfl⟩ := qmap_surj s x y q
  exact hacyc.not_transGen_self a (transGen_of_transGen_merge hflow hqq rfl rfl)
/-- Every `FlowStep G` preserves `IsTransitivelyReduced` on `reducedDigraph`. -/
theorem isTransitivelyReduced_reducedDigraph_of_flowStep {s' : Setoid V}
    (htr : IsTransitivelyReduced (reducedDigraph G s)) (hstep : FlowStep G s s') :
    IsTransitivelyReduced (reducedDigraph G s') := by
  obtain ⟨x, y, -, hflow, rfl⟩ := flowStep_unpack hstep; rw [isTransitivelyReduced_iff] at htr ⊢
  intro q₁ q₂ hadj q₃ ⟨h₁₃, h₃₂⟩; obtain ⟨a, rfl⟩ := qmap_surj s x y q₁
  obtain ⟨b, rfl⟩ := qmap_surj s x y q₂; obtain ⟨w, rfl⟩ := qmap_surj s x y q₃
  exact htr ((rdig_adj_of_flow hflow).mp hadj).2 w
    ⟨transGen_of_transGen_merge hflow h₁₃ (qmap_outRep x y a) rfl,
      transGen_of_transGen_merge hflow h₃₂ rfl (qmap_inRep x y b)⟩

private def botUnmk : Quotient (⊥ : Setoid V) → V := Quotient.lift id fun _ _ h ↦ h
private lemma bot_adj_iff (hG : G.IsLoopless) {q₁ q₂ : Quotient (⊥ : Setoid V)} :
    (rdig G ⊥).Adj q₁ q₂ ↔ G.Adj (botUnmk q₁) (botUnmk q₂) := by
  obtain ⟨u, rfl⟩ := qrep q₁; obtain ⟨v, rfl⟩ := qrep q₂
  exact reducedDigraph_adj.trans ⟨fun ⟨⟨u', v', hu, hv, h⟩, _⟩ ↦
      (@Quotient.exact V ⊥ u' u hu) ▸ (@Quotient.exact V ⊥ v' v hv) ▸ h,
    fun h ↦ ⟨⟨u, v, rfl, rfl, h⟩, fun e ↦ hG.ne_of_adj h (@Quotient.exact V ⊥ u v e)⟩⟩
private lemma transGen_bot_iff (hG : G.IsLoopless) {q₁ q₂ : Quotient (⊥ : Setoid V)} :
    TransGen (rdig G ⊥).Adj q₁ q₂ ↔ TransGen G.Adj (botUnmk q₁) (botUnmk q₂) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | single hs => exact .single ((bot_adj_iff hG).mp hs)
    | tail _ hs ih => exact ih.tail ((bot_adj_iff hG).mp hs)
  · obtain ⟨u, rfl⟩ := qrep q₁; obtain ⟨v, rfl⟩ := qrep q₂; change TransGen G.Adj u v at h
    induction h with
    | single hs => exact .single ((bot_adj_iff hG (q₁ := qmk ⊥ u) (q₂ := qmk ⊥ _)).mpr hs)
    | tail _ hs ih => exact ih.tail ((bot_adj_iff hG (q₁ := qmk ⊥ _) (q₂ := qmk ⊥ _)).mpr hs)
/-- Multi-step `FlowStep G` reductions from `⊥` preserve acyclicity. -/
theorem isAcyclic_reducedDigraph_of_reflTransGen_flowStep (hG : G.IsAcyclic)
    (hsteps : ReflTransGen (FlowStep G) ⊥ s) : (reducedDigraph G s).IsAcyclic := by
  induction hsteps with
  | refl => exact isAcyclic_iff.mpr fun _ hqq ↦
      hG.not_transGen_self _ ((transGen_bot_iff hG.isLoopless).mp hqq)
  | tail _ hstep ih => exact isAcyclic_reducedDigraph_of_flowStep ih hstep
/-- Multi-step `FlowStep G` reductions from `⊥` preserve `IsTransitivelyReduced`. -/
theorem isTransitivelyReduced_reducedDigraph_of_reflTransGen_flowStep
    (htr : IsTransitivelyReduced G) (hsteps : ReflTransGen (FlowStep G) ⊥ s) :
    IsTransitivelyReduced (reducedDigraph G s) := by
  induction hsteps with
  | refl =>
    refine isTransitivelyReduced_iff.mpr fun _ _ hadj q₃ ⟨h₁₃, h₃₂⟩ ↦ ?_
    exact (isTransitivelyReduced_iff.mp htr) ((bot_adj_iff htr.isLoopless).mp hadj) (botUnmk q₃)
      ⟨(transGen_bot_iff htr.isLoopless).mp h₁₃, (transGen_bot_iff htr.isLoopless).mp h₃₂⟩
  | tail _ hstep ih => exact isTransitivelyReduced_reducedDigraph_of_flowStep ih hstep

private lemma tcl_reducedDigraph_adj_iff (hG : G.IsAcyclic)
    (hsteps : ReflTransGen (FlowStep G) ⊥ s) {u v : V} (hne : qmk s u ≠ qmk s v) :
    (tcl (rdig G s)).Adj (qmk s u) (qmk s v) ↔ (tcl G).Adj u v := by
  rw [rdig, IsAcyclic.tcl_adj_iff (isAcyclic_reducedDigraph_of_reflTransGen_flowStep hG hsteps),
    IsAcyclic.tcl_adj_iff hG]; revert u v; induction hsteps with
  | refl => intro _ _ _; exact transGen_bot_iff hG.isLoopless
  | @tail t _ _ hstep ih =>
    intro u v hne; obtain ⟨x, y, -, hflow, rfl⟩ := flowStep_unpack hstep
    change _ ≠ qmap t x y (qmk t v) at hne; rw [← qmap_mk t x y u] at hne
    rw [← qmap_mk t x y u, ← qmap_mk t x y v]
    exact (transGen_merge_iff_of_ne hflow hne).trans (ih fun h ↦ hne (congrArg (qmap t x y) h))
/-- Along `FlowStep G` from `⊥` on acyclic `G`, `classPart s` is a modular partition of `tcl G`. -/
theorem isModularPartition_tcl_classPart (hG : G.IsAcyclic)
    (hsteps : ReflTransGen (FlowStep G) ⊥ s) : (tcl G).IsModularPartition (classPart s) := by
  refine isModularPartition_iff.mpr ⟨fun c ↦ let ⟨v, hv⟩ := qrep c; ⟨v, mem_classPart_iff.mpr hv⟩,
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂),
    Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.mpr ⟨qmk s v, rfl⟩,
    fun c ↦ isModule_iff.mpr fun x hx u v hu hv ↦ ?_⟩
  rw [mem_classPart_iff] at hx hu hv
  have hxu : qmk s x ≠ qmk s u := fun h ↦ hx (h.trans hu)
  have hxv : qmk s x ≠ qmk s v := fun h ↦ hx (h.trans hv)
  rw [← tcl_reducedDigraph_adj_iff hG hsteps hxu, ← tcl_reducedDigraph_adj_iff hG hsteps hxv,
    ← tcl_reducedDigraph_adj_iff hG hsteps hxu.symm,
    ← tcl_reducedDigraph_adj_iff hG hsteps hxv.symm]
  dsimp only [qmk]; rw [hu, hv]; exact ⟨Iff.rfl, Iff.rfl⟩
/-- Transitive closure commutes with modular quotienting along `FlowStep G` reductions from `⊥`. -/
theorem tcl_reducedDigraph_eq_modularQuotient (hG : G.IsAcyclic)
    (hsteps : ReflTransGen (FlowStep G) ⊥ s) :
    tcl (reducedDigraph G s) = (tcl G).modularQuotient (classPart s) := by
  have hP := isModularPartition_tcl_classPart hG hsteps
  have hloop := isLoopless_tcl_iff.mpr (isLoopless_reducedDigraph G s); ext c₁ c₂
  obtain ⟨u, rfl⟩ := qrep c₁; obtain ⟨v, rfl⟩ := qrep c₂
  rcases eq_or_ne (qmk s u) (qmk s v) with heq | hne
  · rw [heq]; exact iff_of_false (hloop _) (isLoopless_modularQuotient _ _ _)
  · rw [tcl_reducedDigraph_adj_iff hG hsteps hne,
      hP.modularQuotient_adj_iff_of_mem hne (mem_classPart_iff.mpr rfl) (mem_classPart_iff.mpr rfl)]
/-- Transitive closure commutes with `reducedDigraph` along `FlowStep G` reductions from `⊥`. -/
theorem tcl_reducedDigraph_eq_reducedDigraph_tcl (hG : G.IsAcyclic)
    (hsteps : ReflTransGen (FlowStep G) ⊥ s) :
    tcl (reducedDigraph G s) = reducedDigraph (tcl G) s := by
  rw [tcl_reducedDigraph_eq_modularQuotient hG hsteps]; ext c₁ c₂
  simp only [modularQuotient_adj, reducedDigraph_adj, mem_classPart_iff]
  exact ⟨fun ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨⟨u, v, hu, hv, hadj⟩, hne⟩,
    fun ⟨⟨u, v, hu, hv, hadj⟩, hne⟩ ↦ ⟨hne, u, hu, v, hv, hadj⟩⟩
end QuotientCoherenceAndInvariants

/-! ### 3. Confluence and Termination of Sequential and Parallel Flow Rules -/

section ConfluenceAndTermination
variable {V : Type*} {G : Digraph V} {s : Setoid V}

private lemma flowStep_seq {x y : Quotient s} (h : seqFlow (rdig G s) x y) :
    FlowStep G s (mcls s x y) := flowStep_iff.mpr (.inl (seqStep_iff.mpr ⟨x, y, h, rfl⟩))
private lemma flowStep_par {x y : Quotient s} (h : parFlow (rdig G s) x y) :
    FlowStep G s (mcls s x y) := flowStep_iff.mpr (.inr (parStep_iff.mpr ⟨x, y, h, rfl⟩))
private lemma mcls_disjoint_comm {x₁ y₁ x₂ y₂ : Quotient s}
    (h11 : x₂ ≠ x₁) (h12 : x₂ ≠ y₁) (h21 : y₂ ≠ x₁) (h22 : y₂ ≠ y₁) :
    mcls (mcls s x₁ y₁) (qmap s x₁ y₁ x₂) (qmap s x₁ y₁ y₂) =
      mcls (mcls s x₂ y₂) (qmap s x₂ y₂ x₁) (qmap s x₂ y₂ y₁) := by
  ext u v; simp only [mcls, mergeClasses_rel, ← qmap_mk, qmap_eq_iff]; grind
private lemma mcls_overlap_eq {a b c : Quotient s} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    mcls (mcls s a b) (qmap s a b b) (qmap s a b c) =
      mcls (mcls s b c) (qmap s b c a) (qmap s b c b) := by
  ext u v; simp only [mcls, mergeClasses_rel, ← qmap_mk, qmap_eq_iff]; grind
private lemma step_after_disjoint_step {x₁ y₁ x₂ y₂ : Quotient s}
    (hf₁ : seqFlow (rdig G s) x₁ y₁ ∨ parFlow (rdig G s) x₁ y₁)
    (hf₂ : seqFlow (rdig G s) x₂ y₂ ∨ parFlow (rdig G s) x₂ y₂)
    (hx₂x₁ : x₂ ≠ x₁) (hx₂y₁ : x₂ ≠ y₁) (hy₂y₁ : y₂ ≠ y₁) :
    FlowStep G (mcls s x₁ y₁) (mcls (mcls s x₁ y₁) (qmap s x₁ y₁ x₂) (qmap s x₁ y₁ y₂)) := by
  have hf_ne : ∀ {v}, x₂ ≠ v → qmap s x₁ y₁ x₂ ≠ qmap s x₁ y₁ v :=
    fun huv h ↦ huv ((qmap_inj hx₂x₁ hx₂y₁).mp h)
  rcases hf₂ with hseq₂ | hpar₂
  · exact flowStep_seq (seqFlow_merge_of_flow x₂ y₂ hf₁
      (hf_ne (hseq₂.ne_of_isLoopless (isLoopless_reducedDigraph G s)))
      (by simpa [outRep, inRep, hx₂x₁, hy₂y₁] using hseq₂))
  · exact flowStep_par (parFlow_merge_of_flow hf₁ hpar₂ (hf_ne (parFlow_iff.mp hpar₂).1))
private lemma parFlow_overlap_join {a b c : Quotient s} (hab : parFlow (rdig G s) a b)
    (hbc : parFlow (rdig G s) b c) (hac : a ≠ c) :
    ∃ d, ReflGen (FlowStep G) (mcls s a b) d ∧ ReflGen (FlowStep G) (mcls s b c) d := by
  have hab_ne := (parFlow_iff.mp hab).1; have hbc_ne := (parFlow_iff.mp hbc).1
  exact ⟨_, .single (flowStep_par (parFlow_merge_of_flow (.inr hab) hbc
      fun h ↦ hbc_ne.symm ((qmap_inj hac.symm hbc_ne.symm).mp h.symm))),
    mcls_overlap_eq hab_ne hbc_ne hac ▸ .single (flowStep_par
      (parFlow_merge_of_flow (.inr hbc) hab fun h ↦ hab_ne ((qmap_inj hab_ne hac).mp h)))⟩
private lemma seqFlow_overlap_join {a b c : Quotient s} (hab : seqFlow (rdig G s) a b)
    (hbc : seqFlow (rdig G s) b c) (hac : a ≠ c) :
    ∃ d, ReflGen (FlowStep G) (mcls s a b) d ∧ ReflGen (FlowStep G) (mcls s b c) d := by
  have hab_ne := hab.ne_of_isLoopless (isLoopless_reducedDigraph G s)
  have hbc_ne := hbc.ne_of_isLoopless (isLoopless_reducedDigraph G s)
  have hne1 : qmap s a b b ≠ qmap s a b c := by
    rw [qmap, ← qmap_same s a b]; exact (qmap_ne_iff.mpr ⟨hac.symm, hbc_ne.symm⟩).symm
  exact ⟨_, .single (flowStep_seq (seqFlow_merge_of_flow b c (.inl hab) hne1
      (by simpa [outRep, inRep, hab_ne.symm, hbc_ne.symm] using hbc))),
    mcls_overlap_eq hab_ne hbc_ne hac ▸ .single (flowStep_seq (seqFlow_merge_of_flow a b
      (.inl hbc) (qmap_ne_iff.mpr ⟨hab_ne, hac⟩)
      (by simpa [outRep, inRep, hab_ne, hbc_ne] using hab)))⟩

/-- Strong one-step diamond property: any two `FlowStep G` steps from `s` join in `≤ 1` step. -/
theorem exists_reflGen_flowStep_diamond {s₁ s₂ : Setoid V}
    (h₁ : FlowStep G s s₁) (h₂ : FlowStep G s s₂) :
    ∃ d : Setoid V, ReflGen (FlowStep G) s₁ d ∧ ReflGen (FlowStep G) s₂ d := by
  obtain ⟨x₁, y₁, hne₁, hf₁, rfl⟩ := flowStep_unpack h₁
  obtain ⟨x₂, y₂, -, hf₂, rfl⟩ := flowStep_unpack h₂
  by_cases hsame : ({x₁, y₁} : Set (Quotient s)) = {x₂, y₂}
  · have hm_eq : mcls s x₁ y₁ = mcls s x₂ y₂ := by
      have hx₁ : x₁ ∈ ({x₂, y₂} : Set _) := hsame ▸ .inl rfl
      have hy₁ : y₁ ∈ ({x₂, y₂} : Set _) := hsame ▸ .inr rfl
      rcases hx₁ with rfl | rfl <;> rcases hy₁ with rfl | rfl
      exacts [(hne₁ rfl).elim, rfl, mergeClasses_comm s _ _, (hne₁ rfl).elim]
    exact ⟨_, .refl, hm_eq ▸ .refl⟩
  · by_cases hdisj : Disjoint ({x₁, y₁} : Set (Quotient s)) {x₂, y₂}
    · have hd : ∀ {u v}, u ∈ ({x₂, y₂} : Set _) → v ∈ ({x₁, y₁} : Set _) → u ≠ v :=
        fun hu hv e ↦ Set.disjoint_left.mp hdisj (e ▸ hv) hu
      have h11 := hd (.inl rfl) (.inl rfl); have h12 := hd (.inl rfl) (.inr rfl)
      have h21 := hd (.inr rfl) (.inl rfl); have h22 := hd (.inr rfl) (.inr rfl)
      exact ⟨_, .single (step_after_disjoint_step hf₁ hf₂ h11 h12 h22),
        mcls_disjoint_comm h11 h12 h21 h22 ▸
          .single (step_after_disjoint_step hf₂ hf₁ h11.symm h21.symm h22.symm)⟩
    · obtain ⟨v, hv₁, hv₂⟩ := Set.not_disjoint_iff.mp hdisj
      have hmix : ∀ {a b c d : Quotient s}, seqFlow (rdig G s) a b → parFlow (rdig G s) c d →
          v ∈ ({a, b} : Set _) → v ∈ ({c, d} : Set _) → False := fun hs hp ha hc ↦ by
        rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
        exacts [not_parFlow_left_of_seqFlow hs hp, not_parFlow_left_of_seqFlow hs hp.symm,
          not_parFlow_right_of_seqFlow hs hp, not_parFlow_right_of_seqFlow hs hp.symm]
      rcases hf₁ with hseq₁ | hpar₁ <;> rcases hf₂ with hseq₂ | hpar₂
      · rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
        · exact (hsame (by rw [hseq₁.eq_right hseq₂])).elim
        · obtain ⟨d, hd₂, hd₁⟩ :=
            seqFlow_overlap_join hseq₂ hseq₁ fun h ↦ hsame (by rw [h, Set.pair_comm])
          exact ⟨d, hd₁, hd₂⟩
        · exact seqFlow_overlap_join hseq₁ hseq₂ fun h ↦ hsame (by rw [h, Set.pair_comm])
        · exact (hsame (by rw [hseq₁.eq_left hseq₂])).elim
      · exact (hmix hseq₁ hpar₂ hv₁ hv₂).elim
      · exact (hmix hseq₂ hpar₁ hv₂ hv₁).elim
      · rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
        · rw [mcls, mergeClasses_comm s v y₁]
          exact parFlow_overlap_join hpar₁.symm hpar₂ fun h ↦ hsame (by rw [h])
        · rw [mcls, mergeClasses_comm s v y₁, mergeClasses_comm s x₂ v]
          exact parFlow_overlap_join hpar₁.symm hpar₂.symm fun h ↦ hsame (by rw [h, Set.pair_comm])
        · exact parFlow_overlap_join hpar₁ hpar₂ fun h ↦ hsame (by rw [h, Set.pair_comm])
        · rw [mcls, mergeClasses_comm s x₂ v]
          exact parFlow_overlap_join hpar₁ hpar₂.symm fun h ↦ hsame (by rw [h])

/-- `FlowStep G` is locally confluent on arbitrary vertex types. -/
theorem isLocallyConfluent_flowStep (G : Digraph V) : Relation.IsLocallyConfluent (FlowStep G) :=
  Relation.isLocallyConfluent_iff.mpr fun _ _ _ h₁ h₂ ↦
    let ⟨d, hd₁, hd₂⟩ := exists_reflGen_flowStep_diamond h₁ h₂
    ⟨d, reflGen_le_reflTransGen _ _ hd₁, reflGen_le_reflTransGen _ _ hd₂⟩
/-- On a finite vertex type `V`, `FlowStep G` is terminating (`Nat.card (Quotient s)` decreases). -/
theorem isTerminating_flowStep [Finite V] (G : Digraph V) :
    Relation.IsTerminating (FlowStep G) := by
  refine Subrelation.wf (r := InvImage (· < ·) fun t : Setoid V ↦ Nat.card (Quotient t))
    (fun {s₂ s₁} hstep ↦ ?_) (InvImage.wf _ wellFounded_lt)
  obtain ⟨x, y, hxy, -, rfl⟩ := flowStep_unpack hstep
  have _ : Fintype (Quotient s₁) := Fintype.ofFinite _
  have _ : Fintype (Quotient (mcls s₁ x y)) := Fintype.ofFinite _
  change Nat.card (Quotient (mcls s₁ x y)) < Nat.card (Quotient s₁)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective (qmap s₁ x y) (qmap_surj s₁ x y)
    fun hinj ↦ hxy (hinj (qmap_same s₁ x y))
/-- On finite `V`, `FlowStep G` is confluent by Newman's diamond lemma. -/
theorem isConfluent_flowStep_of_finite [Finite V] (G : Digraph V) :
    Relation.IsConfluent (FlowStep G) :=
  Relation.isConfluent_of_isTerminating_of_isLocallyConfluent
    (isTerminating_flowStep G) (isLocallyConfluent_flowStep G)
/-- `FlowStep G` is confluent on arbitrary vertex types via its one-step diamond property. -/
theorem isConfluent_flowStep (G : Digraph V) : Relation.IsConfluent (FlowStep G) :=
  Relation.isConfluent_iff.mpr fun _ _ _ h₁ h₂ ↦ Relation.church_rosser
    (fun _ _ _ ha hb ↦ let ⟨d, hd₁, hd₂⟩ := exists_reflGen_flowStep_diamond ha hb
      ⟨d, hd₁, reflGen_le_reflTransGen _ _ hd₂⟩) h₁ h₂
/-- On finite `V`, every vertex partition `s : Setoid V` reduces to a `FlowStep G` normal form. -/
theorem flowNormalForm_exists [Finite V] (G : Digraph V) (s : Setoid V) :
    ∃ s' : Setoid V, Relation.HasNormalForm (FlowStep G) s s' :=
  Relation.exists_hasNormalForm_of_isTerminating (isTerminating_flowStep G) s
/-- On finite `V`, the `FlowStep G` normal form of any partition `s` is unique. -/
theorem flowNormalForm_unique [Finite V] {s₁ s₂ : Setoid V}
    (h₁ : Relation.HasNormalForm (FlowStep G) s s₁)
    (h₂ : Relation.HasNormalForm (FlowStep G) s s₂) :
    s₁ = s₂ :=
  Relation.normalForm_unique_of_isTerminating_of_isLocallyConfluent
    (isTerminating_flowStep G) (isLocallyConfluent_flowStep G) h₁ h₂
end ConfluenceAndTermination

/-! ### 4. Elimination of Prime-Free Modules in Flow Normal Form -/

section PrimeFreeElimination
variable {V : Type*} {G : Digraph V} {s : Setoid V}

private lemma tcl_reverse (D : Digraph V) : tcl D.reverse = (tcl D).reverse := by
  ext a c; simp only [tcl_adj_iff, reverse_adj, transGen_reverse_iff, ne_comm]
private lemma isTransitivelyReduced_reverse_iff {D : Digraph V} :
    IsTransitivelyReduced D.reverse ↔ IsTransitivelyReduced D := by
  simp only [isTransitivelyReduced_iff, reverse_adj, transGen_reverse_iff, and_comm]
  exact ⟨fun h _ _ huv ↦ h huv, fun h _ _ huv ↦ h huv⟩
/-- If `{a, b}` is a module of `tcl G`, then `anc G a \ {a, b} = anc G b \ {a, b}`. -/
theorem anc_sdiff_pair_eq_of_isModule_tcl {a b : V} (hmod : (tcl G).IsModule {a, b}) :
    anc G a \ {a, b} = anc G b \ {a, b} := by
  ext u; simp only [Set.mem_sdiff, mem_anc_iff]
  exact and_congr_left fun hu ↦ hmod.adj_iff_right hu (.inl rfl) (.inr rfl)
/-- If `{a, b}` is a module of `tcl G`, then `desc G a \ {a, b} = desc G b \ {a, b}`. -/
theorem desc_sdiff_pair_eq_of_isModule_tcl {a b : V} (hmod : (tcl G).IsModule {a, b}) :
    desc G a \ {a, b} = desc G b \ {a, b} := by
  ext u; simp only [Set.mem_sdiff, mem_desc_iff]
  exact and_congr_left fun hu ↦ hmod.adj_iff_left hu (.inl rfl) (.inr rfl)

private lemma outNeighborSet_eq_singleton_of_pair_module_tcl {H : Digraph V} {a b : V}
    (hacyc : H.IsAcyclic) (htr : IsTransitivelyReduced H) (hmod : (tcl H).IsModule {a, b})
    (hab : H.Adj a b) : H.outNeighborSet a = {b} := by
  have hdd := desc_sdiff_pair_eq_of_isModule_tcl hmod
  have hloop := isLoopless_tcl_iff.mpr hacyc.isLoopless
  ext w; simp only [mem_outNeighborSet_iff, Set.mem_singleton_iff]
  refine ⟨fun haw ↦ by_contra fun hwb ↦ ?_, (· ▸ hab)⟩
  have hw : w ∈ desc H a \ {a, b} :=
    ⟨mem_desc_iff.mpr (le_tcl H haw), by simp [(hloop.ne_of_adj (le_tcl H haw)).symm, hwb]⟩
  rw [hdd] at hw; exact (isTransitivelyReduced_iff.mp htr) haw b
    ⟨.single hab, (IsAcyclic.tcl_adj_iff hacyc b w).mp (mem_desc_iff.mp hw.1)⟩
private lemma outNeighborSet_eq_of_not_adj_of_pair_module_tcl {H : Digraph V} {a b : V}
    (hacyc : H.IsAcyclic) (htr : IsTransitivelyReduced H) (hmod : (tcl H).IsModule {a, b})
    (hab : ¬ H.Adj a b) (hba : ¬ H.Adj b a) : H.outNeighborSet a = H.outNeighborSet b := by
  have hdd := desc_sdiff_pair_eq_of_isModule_tcl hmod
  have hloop := isLoopless_tcl_iff.mpr hacyc.isLoopless
  have hdisj : ∀ {x y}, ¬ H.Adj x y → desc H x \ {x, y} = desc H y \ {x, y} →
      Disjoint (desc H x) {x, y} := fun {x y} hnxy hd ↦ Set.disjoint_left.mpr fun w hw h ↦ by
    rcases h with rfl | rfl
    · exact hloop _ (mem_desc_iff.mp hw)
    · obtain ⟨u, hxu, huw⟩ :=
        TransGen.head'_iff.mp ((IsAcyclic.tcl_adj_iff hacyc x w).mp (mem_desc_iff.mp hw))
      have hne : u ≠ w := fun e ↦ hnxy (e ▸ hxu)
      have hu_tr : TransGen H.Adj u w :=
        (huw.cases_head.resolve_left hne).elim fun z hz ↦ TransGen.head'_iff.mpr ⟨z, hz.1, hz.2⟩
      have hu : u ∈ desc H x \ {x, w} :=
        ⟨mem_desc_iff.mpr (le_tcl H hxu), by simp [(hacyc.isLoopless.ne_of_adj hxu).symm, hne]⟩
      rw [hd] at hu; exact hacyc.not_transGen_symm hu_tr
        ((IsAcyclic.tcl_adj_iff hacyc w u).mp (mem_desc_iff.mp hu.1))
  have hdesc_eq : desc H a = desc H b := by
    have hb := Set.pair_comm b a ▸ hdisj hba (Set.pair_comm a b ▸ hdd.symm)
    rwa [(hdisj hab hdd).sdiff_eq_left, hb.sdiff_eq_left] at hdd
  have hsub : ∀ {x y}, desc H x = desc H y → H.outNeighborSet x ⊆ H.outNeighborSet y :=
    fun {x y} heq w hxw ↦ by
      obtain ⟨z, hyz, hzw⟩ := TransGen.head'_iff.mp
        ((IsAcyclic.tcl_adj_iff hacyc y w).mp
          (mem_desc_iff.mp (heq ▸ mem_desc_iff.mpr (le_tcl H hxw))))
      rcases hzw.cases_head with rfl | ⟨t, hzt, htw⟩
      · exact hyz
      · exact ((isTransitivelyReduced_iff.mp htr) hxw z ⟨(IsAcyclic.tcl_adj_iff hacyc x z).mp
          (mem_desc_iff.mp (heq.symm ▸ mem_desc_iff.mpr (le_tcl H hyz))),
          TransGen.head'_iff.mpr ⟨t, hzt, htw⟩⟩).elim
  exact Set.Subset.antisymm (hsub hdesc_eq) (hsub hdesc_eq.symm)

/-- In an acyclic transitively reduced digraph `H` admitting neither `seqFlow` nor `parFlow`,
`tcl H` contains no two-element module `{a, b}` (`a ≠ b`). -/
theorem no_pair_module_tcl_of_isNormalForm {H : Digraph V} (hacyc : H.IsAcyclic)
    (htr : IsTransitivelyReduced H) (hnseq : ∀ x y : V, ¬ seqFlow H x y)
    (hnpar : ∀ x y : V, ¬ parFlow H x y) {a b : V} (hab_ne : a ≠ b) :
    ¬ (tcl H).IsModule {a, b} := by
  intro hmod; have hmod_rev : (tcl H.reverse).IsModule {a, b} := by
    rw [tcl_reverse]; exact isModule_reverse_iff.mpr hmod
  have hseq_adj : ∀ {x y}, (tcl H).IsModule {x, y} → (tcl H.reverse).IsModule {y, x} →
      H.Adj x y → seqFlow H x y := fun h₁ h₂ hxy ↦
    seqFlow_iff.mpr ⟨outNeighborSet_eq_singleton_of_pair_module_tcl hacyc htr h₁ hxy, by
      rw [← outNeighborSet_reverse]
      exact outNeighborSet_eq_singleton_of_pair_module_tcl (isAcyclic_reverse_iff.mpr hacyc)
        (isTransitivelyReduced_reverse_iff.mpr htr) h₂ hxy⟩
  by_cases hab : H.Adj a b
  · exact hnseq a b (hseq_adj hmod (Set.pair_comm a b ▸ hmod_rev) hab)
  · by_cases hba : H.Adj b a
    · exact hnseq b a (hseq_adj (Set.pair_comm a b ▸ hmod) hmod_rev hba)
    · exact hnpar a b (parFlow_iff.mpr ⟨hab_ne, by
          rw [← outNeighborSet_reverse, ← outNeighborSet_reverse]
          exact outNeighborSet_eq_of_not_adj_of_pair_module_tcl (isAcyclic_reverse_iff.mpr hacyc)
            (isTransitivelyReduced_reverse_iff.mpr htr) hmod_rev hba hab,
        outNeighborSet_eq_of_not_adj_of_pair_module_tcl hacyc htr hmod hab hba⟩)

private lemma exists_module_two_fiber_of_isPrimeFree {U α : Type*} [Finite U] {K : Digraph U}
    (hpf : IsPrimeFree K) {f : U → α} (hf : ∃ u₁ u₂ : U, f u₁ ≠ f u₂) :
    ∃ (c₁ c₂ : α) (A : Set U), c₁ ≠ c₂ ∧ K.IsModule A ∧ f '' A = {c₁, c₂} := by
  obtain ⟨u₁, u₂, hne₀⟩ := hf; have _ : Nonempty U := ⟨u₁⟩
  let fam := {N : Set U | K.IsStrongModule N ∧ (f '' N).Nontrivial}
  obtain ⟨N, hNmin⟩ := (Set.toFinite fam).exists_minimal
    ⟨Set.univ, K.isStrongModule_univ, ⟨f u₁, ⟨u₁, trivial, rfl⟩, f u₂, ⟨u₂, trivial, rfl⟩, hne₀⟩⟩
  rcases hNmin.prop with ⟨hNstr, hNf_nt⟩
  have hNnt : N.Nontrivial := let ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩ := hNf_nt
    ⟨x, hx, y, hy, fun h ↦ hxy (congrArg f h)⟩
  let CM := K.ChildModule N; let Q := K.childQuotient N
  have hchild_sub : ∀ d : CM, (f '' d.1).Subsingleton := fun d ↦ by
    by_contra hnt; exact d.2.ssubset.not_subset ((minimal_subset_iff'.mp hNmin).2
      ⟨d.2.isStrongModule, Set.not_subsingleton_iff.mp hnt⟩ d.2.subset)
  let g : CM → α := fun d ↦ f d.2.nonempty.choose
  have hg_mem : ∀ (d : CM) {u : U}, u ∈ d.1 → f u = g d := fun d {_} hu ↦
    hchild_sub d ⟨_, hu, rfl⟩ ⟨_, d.2.nonempty.choose_spec, rfl⟩
  have hg_nt : ∃ d₁ d₂ : CM, g d₁ ≠ g d₂ := by
    rcases hNf_nt with ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩
    obtain ⟨Cx, ⟨hCx, hxC⟩, -⟩ := existsUnique_isChildModule_mem (D := K) hNnt hx
    obtain ⟨Cy, ⟨hCy, hyC⟩, -⟩ := existsUnique_isChildModule_mem (D := K) hNnt hy
    exact ⟨⟨Cx, hCx⟩, ⟨Cy, hCy⟩, fun e ↦
      hxy ((hg_mem ⟨Cx, hCx⟩ hxC).trans (e.trans (hg_mem ⟨Cy, hCy⟩ hyC).symm))⟩
  have hpair_q : ∃ d₁ d₂ : CM, g d₁ ≠ g d₂ ∧ Q.IsModule {d₁, d₂} := by
    rcases K.childQuotient_classification hNstr hNnt with hs | hp | ho | hpr
    · obtain ⟨d₁, d₂, hne⟩ := hg_nt; have hs' := (isSeriesQuotient_iff.mp hs).2
      exact ⟨d₁, d₂, hne, isModule_iff.mpr fun d hd x y hx hy ↦
        have hdx : d ≠ x := fun h ↦ hd (h ▸ hx); have hdy : d ≠ y := fun h ↦ hd (h ▸ hy)
        ⟨iff_of_true (hs' hdx) (hs' hdy), iff_of_true (hs' hdx.symm) (hs' hdy.symm)⟩⟩
    · obtain ⟨d₁, d₂, hne⟩ := hg_nt; have hp' := (isParallelQuotient_iff.mp hp).2
      exact ⟨d₁, d₂, hne, isModule_iff.mpr fun _ _ _ _ _ _ ↦
        ⟨iff_of_false (@hp' _ _) (@hp' _ _), iff_of_false (@hp' _ _) (@hp' _ _)⟩⟩
    · rcases isOrderedQuotient_iff.mp ho with ⟨_, htourn, htr⟩; obtain ⟨p, q, hpq_ne⟩ := hg_nt
      let P : Set (CM × CM) := {x | Q.Adj x.1 x.2 ∧ g x.1 ≠ g x.2}
      let I (x : CM × CM) : Set CM := {z | Q.Adj x.1 z ∧ Q.Adj z x.2}
      have hPne : P.Nonempty := (htourn.adj_or_adj fun h ↦ hpq_ne (congrArg g h)).elim
        (fun h ↦ ⟨(p, q), h, hpq_ne⟩) (fun h ↦ ⟨(q, p), h, hpq_ne.symm⟩)
      obtain ⟨_, hImin⟩ := (Set.toFinite (I '' P)).exists_minimal (hPne.image I)
      rcases hImin.prop with ⟨⟨d₁, d₂⟩, ⟨hd₁d₂, hgd₁₂⟩, rfl⟩
      have hno_btw : ∀ d, ¬ (Q.Adj d₁ d ∧ Q.Adj d d₂) := fun d ⟨h1, h2⟩ ↦ by
        by_cases hgd : g d₁ = g d
        · exact htourn.isLoopless d (((minimal_subset_iff'.mp hImin).2
            ⟨(d, d₂), ⟨h2, hgd ▸ hgd₁₂⟩, rfl⟩ fun _ ⟨z1, z2⟩ ↦ ⟨htr.trans h1 z1, z2⟩) ⟨h1, h2⟩).1
        · exact htourn.isLoopless d (((minimal_subset_iff'.mp hImin).2
            ⟨(d₁, d), ⟨h1, hgd⟩, rfl⟩ fun _ ⟨z1, z2⟩ ↦ ⟨z1, htr.trans z2 h2⟩) ⟨h1, h2⟩).2
      refine ⟨d₁, d₂, hgd₁₂, isModule_iff.mpr fun d hd x y hx hy ↦ ?_⟩
      have hd₁ : d ≠ d₁ := fun h ↦ hd (h ▸ .inl rfl)
      have hd₂ : d ≠ d₂ := fun h ↦ hd (h ▸ .inr rfl)
      have h12 : Q.Adj d d₁ ↔ Q.Adj d d₂ :=
        ⟨(htr.trans · hd₁d₂),
          fun h ↦ (htourn.adj_or_adj hd₁).resolve_right fun h' ↦ hno_btw d ⟨h', h⟩⟩
      have h21 : Q.Adj d₁ d ↔ Q.Adj d₂ d := by
        rw [htourn.adj_iff_not_adj hd₁.symm, htourn.adj_iff_not_adj hd₂.symm, h12]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp only [h12, h21, and_self]
    · exact (isPrimeFree_iff.mp hpf N (isPrimeModule_iff.mpr ⟨hNnt, hNstr, hpr⟩)).elim
  obtain ⟨d₁, d₂, hg_ne, hq_mod⟩ := hpair_q
  have hP := isModularPartition_childPart_induce (D := K) hNnt
  rw [show Q = _ from childQuotient_def K N, ← hP.isModule_biUnion_iff] at hq_mod
  have hU_eq : (⋃ d ∈ ({d₁, d₂} : Set CM), Subtype.val ⁻¹' d.1 : Set N) =
      Subtype.val ⁻¹' (d₁.1 ∪ d₂.1) := by ext; simp
  rw [hU_eq, ← hNstr.isModule.isModule_subset_iff (Set.union_subset d₁.2.subset d₂.2.subset)]
    at hq_mod
  refine ⟨g d₁, g d₂, d₁.1 ∪ d₂.1, hg_ne, hq_mod, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨u, hu | hu, rfl⟩
    exacts [.inl (hg_mem d₁ hu), .inr (Set.mem_singleton_iff.mpr (hg_mem d₂ hu))]
  · rintro _ (rfl | rfl)
    exacts [⟨_, .inl d₁.2.nonempty.choose_spec, rfl⟩, ⟨_, .inr d₂.2.nonempty.choose_spec, rfl⟩]

/-- Every finite nontrivial prime-free digraph contains a two-element module `{x, y}` (`x ≠ y`). -/
theorem exists_pair_isModule_of_isPrimeFree {U : Type*} [Finite U] [Nontrivial U] {K : Digraph U}
    (hpf : IsPrimeFree K) : ∃ x y : U, x ≠ y ∧ K.IsModule {x, y} := by
  obtain ⟨u₁, u₂, hne⟩ := ‹Nontrivial U›
  obtain ⟨x, y, A, hxy, hA, himg⟩ :=
    exists_module_two_fiber_of_isPrimeFree hpf (f := id) ⟨u₁, u₂, hne⟩
  rw [Set.image_id] at himg; exact ⟨x, y, hxy, himg ▸ hA⟩

private lemma eq_quotient_of_isPrimeFree (hacyc : G.IsAcyclic)
    (htr : IsTransitivelyReduced G) (hnf : Relation.HasNormalForm (FlowStep G) ⊥ s)
    {U : Type*} [Finite U] {K : Digraph U} (hpf : IsPrimeFree K) (ι : U → V)
    (hι : ∀ A, K.IsModule A → (tcl G).IsModule (ι '' A)) (u₁ u₂ : U) :
    qmk s (ι u₁) = qmk s (ι u₂) := by
  by_contra hne; rcases Relation.hasNormalForm_iff.mp hnf with ⟨hsteps, hnorm⟩
  rw [Relation.isNormalForm_iff] at hnorm
  obtain ⟨c₁, c₂, A, hc₁₂, hA_mod, hA_img⟩ :=
    exists_module_two_fiber_of_isPrimeFree hpf (f := fun x ↦ qmk s (ι x)) ⟨u₁, u₂, hne⟩
  have hP := isModularPartition_tcl_classPart hacyc hsteps
  have himg : qmk s '' (ι '' A) = {c₁, c₂} := by rwa [Set.image_image]
  have hmod_q : (tcl (rdig G s)).IsModule {c₁, c₂} := by
    rw [rdig, tcl_reducedDigraph_eq_modularQuotient hacyc hsteps, ← himg, isModule_iff]
    rintro x hx _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩; obtain ⟨z, hz⟩ := hP.nonempty x
    have hxu : x ≠ qmk s u := fun h ↦ hx (h ▸ ⟨u, hu, rfl⟩)
    have hxv : x ≠ qmk s v := fun h ↦ hx (h ▸ ⟨v, hv, rfl⟩)
    have hmu : u ∈ classPart s (qmk s u) := mem_classPart_iff.mpr rfl
    have hmv : v ∈ classPart s (qmk s v) := mem_classPart_iff.mpr rfl
    rw [hP.modularQuotient_adj_iff_of_mem hxu hz hmu, hP.modularQuotient_adj_iff_of_mem hxv hz hmv,
      hP.modularQuotient_adj_iff_of_mem hxu.symm hmu hz,
      hP.modularQuotient_adj_iff_of_mem hxv.symm hmv hz]
    exact isModule_iff.mp (hι A hA_mod) (fun h ↦ hx ⟨z, h, mem_classPart_iff.mp hz⟩) hu hv
  exact no_pair_module_tcl_of_isNormalForm
    (isAcyclic_reducedDigraph_of_reflTransGen_flowStep hacyc hsteps)
    (isTransitivelyReduced_reducedDigraph_of_reflTransGen_flowStep htr hsteps)
    (fun _ _ h ↦ hnorm _ (flowStep_seq h)) (fun _ _ h ↦ hnorm _ (flowStep_par h)) hc₁₂ hmod_q

/-- On finite acyclic transitively reduced `G`, reducing `⊥` to a `FlowStep G` normal form `s`
merges every prime-free module `M` of `tcl G` into a single `s`-equivalence class. -/
theorem flowNormalForm_eliminates_primeFreeModule [Finite V] (hacyc : G.IsAcyclic)
    (htr : IsTransitivelyReduced G) (hnf : Relation.HasNormalForm (FlowStep G) ⊥ s) {M : Set V}
    (hM : IsPrimeFreeModule (tcl G) M) : ∀ u ∈ M, ∀ v ∈ M, s.r u v := fun u hu v hv ↦ by
  rcases isPrimeFreeModule_iff.mp hM with ⟨_, hM_mod, hM_pf⟩
  exact @Quotient.exact V s u v (eq_quotient_of_isPrimeFree hacyc htr hnf hM_pf Subtype.val
    (fun A hA ↦ (hM_mod.isModule_image_iff_induce A).mpr hA) ⟨u, hu⟩ ⟨v, hv⟩)
/-- A finite transitively reduced DAG with prime-free `tcl G` has `Subsingleton (Quotient s)`. -/
theorem subsingleton_quotient_of_isPrimeFree_tcl [Finite V] (hacyc : G.IsAcyclic)
    (htr : IsTransitivelyReduced G) (hpf : IsPrimeFree (tcl G))
    (hnf : Relation.HasNormalForm (FlowStep G) ⊥ s) : Subsingleton (Quotient s) := ⟨fun q₁ q₂ ↦ by
  obtain ⟨u, rfl⟩ := qrep q₁; obtain ⟨v, rfl⟩ := qrep q₂
  exact eq_quotient_of_isPrimeFree hacyc htr hnf hpf id (fun A hA ↦ by rwa [Set.image_id]) u v⟩
/-- A finite nonempty transitively reduced DAG with prime-free `tcl G` reduces to one vertex. -/
theorem unique_quotient_of_isPrimeFree_tcl [Finite V] [Nonempty V] (hacyc : G.IsAcyclic)
    (htr : IsTransitivelyReduced G) (hpf : IsPrimeFree (tcl G))
    (hnf : Relation.HasNormalForm (FlowStep G) ⊥ s) :
    Nonempty (Unique (Quotient s)) ∧ Nat.card (Quotient s) = 1 := by
  have hsub := subsingleton_quotient_of_isPrimeFree_tcl hacyc htr hpf hnf
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact ⟨⟨{ default := qmk s v₀, uniq := fun q ↦ hsub.elim q _ }⟩,
    Nat.card_eq_one_iff_exists.mpr ⟨qmk s v₀, fun q ↦ hsub.elim q _⟩⟩

private lemma classPart_subset_root_child_of_reflTransGen [Finite V] (hacyc : G.IsAcyclic)
    (hroot : IsPrimeModule (tcl G) Set.univ) (hsteps : ReflTransGen (FlowStep G) ⊥ s)
    (z : Quotient s) : ∃ c : (tcl G).ChildModule Set.univ, classPart s z ⊆ c.1 := by
  rcases isPrimeModule_iff.mp hroot with ⟨huniv_nt, _, hprime_q⟩
  let CM := (tcl G).ChildModule Set.univ
  have hproper : ∀ {X : Set V}, X.Nonempty → (tcl G).IsModule X → X ≠ Set.univ →
      ∃ c : CM, X ⊆ c.1 := fun {X} hX_ne hX_mod hX_pr ↦ by
    have hstr : ∀ {S : Set V}, (tcl G).IsStrongModule S → S ≠ Set.univ → ∃ c : CM, S ⊆ c.1 :=
      fun {S} hS hS_ne ↦ by
        obtain ⟨x, hxS⟩ := hS.nonempty
        obtain ⟨C, ⟨hC, hxC⟩, -⟩ :=
          existsUnique_isChildModule_mem (D := tcl G) huniv_nt (Set.mem_univ x)
        refine ⟨⟨C, hC⟩, ?_⟩
        rcases hC.isStrongModule.subset_or_subset_of_nonempty_inter hS.isModule ⟨x, hxC, hxS⟩ with
          h | h
        exacts [((isChildModule_iff.mp hC).eq_of_subset
          ⟨ssubset_of_subset_of_ne (Set.subset_univ S) hS_ne, hS⟩ h) ▸ Set.Subset.rfl, h]
    by_cases hX_s : (tcl G).IsStrongModule X
    · exact hstr hX_s hX_pr
    · obtain ⟨c, hc⟩ := hstr (isStrongModule_strongClosure hX_ne) fun hsc_u ↦ by
        obtain ⟨hm, hm_ne, hm_nt⟩ :=
          isModule_childQuotient_strongClosure (isWeakModule_iff.mpr ⟨hX_ne, hX_mod, hX_s⟩)
        rw [hsc_u] at hm hm_ne hm_nt
        exact not_isPrimeDigraph_iff.mpr ⟨_, hm, hm_ne, hm_nt⟩ (isPrimeQuotient_iff.mp hprime_q).2
      exact ⟨c, subset_strongClosure.trans hc⟩
  have htwo_ne : ∀ c₁ c₂ : CM, c₁.1 ∪ c₂.1 ≠ Set.univ := fun c₁ c₂ hu ↦ by
    have hlt : ({c₁, c₂} : Set CM).ncard < (Set.univ : Set CM).ncard :=
      lt_of_le_of_lt ((Set.ncard_insert_le c₁ {c₂}).trans (by rw [Set.ncard_singleton]))
        (by rw [Set.ncard_univ]; exact (isPrimeQuotient_iff.mp hprime_q).1)
    obtain ⟨c₃, -, hc₃⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
    obtain ⟨w, hw⟩ := c₃.2.nonempty
    have h1 := c₃.2.disjoint_of_ne c₁.2 (Subtype.coe_ne_coe.mpr fun e ↦ hc₃ (.inl e))
    have h2 := c₃.2.disjoint_of_ne c₂.2 (Subtype.coe_ne_coe.mpr fun e ↦ hc₃ (.inr e))
    exact (hu.symm ▸ Set.mem_univ w : w ∈ c₁.1 ∪ c₂.1).elim
      (Set.disjoint_left.mp h1 hw) (Set.disjoint_left.mp h2 hw)
  revert z; induction hsteps with
  | refl =>
    intro z; obtain ⟨u, rfl⟩ := qrep z
    obtain ⟨C, ⟨hC, huC⟩, -⟩ :=
      existsUnique_isChildModule_mem (D := tcl G) huniv_nt (Set.mem_univ u)
    exact ⟨⟨C, hC⟩, fun v hv ↦ (@Quotient.exact V ⊥ v u hv) ▸ huC⟩
  | @tail t _ hbt hstep ih =>
    intro z'; obtain ⟨x, y, -, -, rfl⟩ := flowStep_unpack hstep
    obtain ⟨w, rfl⟩ := qmap_surj t x y z'
    by_cases hw : qmap t x y w = qmap t x y x
    · obtain ⟨c₁, hc₁⟩ := ih x; obtain ⟨c₂, hc₂⟩ := ih y
      have hsub_u : classPart (mcls t x y) (qmap t x y w) ⊆ c₁.1 ∪ c₂.1 := fun v hv ↦ by
        rw [mem_classPart_iff, hw] at hv; change qmap t x y (qmk t v) = _ at hv
        rcases qmap_eq_iff.mp hv with h | ⟨h, -⟩ | ⟨h, -⟩
        exacts [.inl (hc₁ h), .inl (hc₁ h), .inr (hc₂ h)]
      have hP' := isModularPartition_tcl_classPart hacyc (hbt.tail hstep)
      exact hproper (hP'.nonempty _) (hP'.isModule _)
        fun huniv ↦ htwo_ne c₁ c₂ (Set.eq_univ_of_subset hsub_u huniv)
    · obtain ⟨hwx, hwy⟩ := qmap_ne_iff.mp hw; obtain ⟨c, hc⟩ := ih w; refine ⟨c, fun v hv ↦ hc ?_⟩
      rw [mem_classPart_iff] at hv; change qmap t x y (qmk t v) = qmap t x y w at hv
      exact ((qmap_inj hwx hwy).mp hv.symm).symm

/-- When `tcl G` has a prime root `Set.univ` with prime-free proper children, `FlowStep G`
normal-form equivalence classes are precisely the root child modules of `tcl G`. -/
theorem normalForm_rel_iff_same_root_child [Finite V] (hacyc : G.IsAcyclic)
    (htr : IsTransitivelyReduced G) (hroot : IsPrimeModule (tcl G) Set.univ)
    (hchildren : ∀ c : (tcl G).ChildModule Set.univ, IsPrimeFree ((tcl G).induce c.1))
    (hnf : Relation.HasNormalForm (FlowStep G) ⊥ s) {u v : V} :
    s.r u v ↔ ∃ c : (tcl G).ChildModule Set.univ, u ∈ c.1 ∧ v ∈ c.1 := by
  refine ⟨fun huv ↦ ?_, fun ⟨c, hu, hv⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := classPart_subset_root_child_of_reflTransGen hacyc hroot
      (Relation.hasNormalForm_iff.mp hnf).1 (qmk s u)
    exact ⟨c, hc rfl, hc (@Quotient.sound V s v u (s.symm huv))⟩
  · exact flowNormalForm_eliminates_primeFreeModule hacyc htr hnf
      (isPrimeFreeModule_iff.mpr ⟨c.2.nonempty, c.2.isModule, hchildren c⟩) u hu v hv
/-- When `tcl G` has a prime root `Set.univ` with prime-free proper children,
`tcl (reducedDigraph G s)` in normal form is isomorphic to `(tcl G).childQuotient Set.univ`. -/
theorem tcl_reducedDigraph_iso_childQuotient_univ_of_single_prime_root [Finite V]
    (hacyc : G.IsAcyclic) (htr : IsTransitivelyReduced G) (hroot : IsPrimeModule (tcl G) Set.univ)
    (hchildren : ∀ c : (tcl G).ChildModule Set.univ, IsPrimeFree ((tcl G).induce c.1))
    (hnf : Relation.HasNormalForm (FlowStep G) ⊥ s) :
    Nonempty ((tcl (reducedDigraph G s)).Iso ((tcl G).childQuotient Set.univ)) := by
  classical
  have hrel {u v : V} :=
    normalForm_rel_iff_same_root_child hacyc htr hroot hchildren hnf (u := u) (v := v)
  let rep (c : (tcl G).ChildModule Set.univ) : V := c.2.nonempty.choose
  have hrep (c : (tcl G).ChildModule Set.univ) : rep c ∈ c.1 := c.2.nonempty.choose_spec
  let φ_fun : (tcl G).ChildModule Set.univ → Quotient s := fun c ↦ qmk s (rep c)
  have hpart : ∀ c, classPart s (φ_fun c) = c.1 := fun c ↦ by
    ext u; simp only [mem_classPart_iff, φ_fun, qmk, @Quotient.eq V s, hrel]
    exact ⟨fun ⟨d, hu, hrd⟩ ↦ Subtype.ext_iff.mp (by_contra fun hne ↦ Set.disjoint_left.mp
      (c.2.disjoint_of_ne d.2 (Subtype.coe_ne_coe.mpr hne)) (hrep c) hrd) ▸ hu,
      fun hu ↦ ⟨c, hu, hrep c⟩⟩
  have hbij : Bijective φ_fun := ⟨fun c₁ c₂ e ↦ Subtype.ext ((hpart c₁).symm.trans (e ▸ hpart c₂)),
    fun q ↦ by
      obtain ⟨u, rfl⟩ := qrep q
      obtain ⟨C, ⟨hC, huC⟩, -⟩ :=
        existsUnique_isChildModule_mem (D := tcl G) (isPrimeModule_iff.mp hroot).1 (Set.mem_univ u)
      exact ⟨⟨C, hC⟩, (@Quotient.sound V s _ _ (hrel.mpr ⟨⟨C, hC⟩, hrep ⟨C, hC⟩, huC⟩))⟩⟩
  refine ⟨({ toEquiv := Equiv.ofBijective φ_fun hbij, map_rel_iff' := fun {c₁ c₂} ↦ ?_ } :
    ((tcl G).childQuotient Set.univ).Iso (tcl (reducedDigraph G s))).symm⟩
  change (tcl (reducedDigraph G s)).Adj (φ_fun c₁) (φ_fun c₂) ↔
    ((tcl G).childQuotient Set.univ).Adj c₁ c₂
  rw [tcl_reducedDigraph_eq_modularQuotient hacyc (Relation.hasNormalForm_iff.mp hnf).1,
    modularQuotient_adj, childQuotient_adj_iff_exists, hpart c₁, hpart c₂, hbij.1.ne_iff]
end PrimeFreeElimination

end Papers.arxiv_1710_04333
