module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moses Ganardi, Markus Lohrey, "A universal
   tree balancing theorem", arXiv:1704.08705, https://arxiv.org/abs/1704.08705. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1704_08705.ZoneEmbeddingFOM
public import Papers.arxiv_1704_08705.NormalFormHierDef
import Mathlib.Tactic.Linarith

/-!
# FOM Computability of Normal-Form Hierarchical Definitions (Theorem 4.6)

Completes Section 4.4 of `arXiv:1704.08705`:

* Pure first-order (1-dimensional) interpretations `refineStep1Interp` and `refineStep2Interp` on
  `hierDefLanguage k A` implementing the two-step normal-form refinement `P.toNormalForm`.
* **Theorem 4.6 (`thm:hierarchical-def`)**: `normalFormHierDef_fomComputable` — for every `k : ℕ`
  and finite alphabet `A`, there is an FOM-computable function mapping every `k`-ordered tree `T`
  of size `n` to a normal-form hierarchical definition `(T, P)` of depth `O(log n)` and
  `O(n / log n)` inequivalent patterns.
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure

/-! ### FO formulas on `hierDefLanguage` for Step 1 and Step 2 -/

section NormalFormFOM

variable {k : ℕ} {A : Type*}

/-- Formula expressing `(Pattern.context r w).Covers T x` in `hierDefLanguage k A`. -/
private noncomputable def hdCtxCoversFOM {α : Type} (r w x : α) :
    FOMFormula (hierDefLanguage k A) α :=
  FOMFormula.and (hdAncFOM r x) (FOMFormula.not (hdAncFOM w x))

private theorem realize_hdCtxCoversFOM {n : ℕ} {T : KOrderedTree k A n} (P : HierarchicalDef T)
    {α : Type} (r w x : α) (env : α → Fin n) :
    (hdCtxCoversFOM (k := k) (A := A) r w x).Realize (inst := P.toStructure) env ↔
      (Pattern.context (env r) (env w)).Covers T (env x) := by
  let _ := P.toStructure
  simp only [hdCtxCoversFOM, FOMFormula.realize_and, FOMFormula.realize_not, realize_hdAncFOM,
    Pattern.covers_context]

private noncomputable def hdStrictSS_FOM {α : Type} (q p : α) :
    FOMFormula (hierDefLanguage k A) α :=
  FOMFormula.and (FOMFormula.not (FOMFormula.eq q p))
    (FOMFormula.all (FOMFormula.imp (hdAncFOM (some q) none) (hdAncFOM (some p) none)))

private noncomputable def hdStrictSC_FOM {α : Type} (q r w : α) :
    FOMFormula (hierDefLanguage k A) α :=
  FOMFormula.all (FOMFormula.imp (hdAncFOM (some q) none)
    (hdCtxCoversFOM (some r) (some w) none))

private noncomputable def hdStrictCS_FOM {α : Type} (q₁ q₂ p : α) :
    FOMFormula (hierDefLanguage k A) α :=
  FOMFormula.all (FOMFormula.imp (hdCtxCoversFOM (some q₁) (some q₂) none)
    (hdAncFOM (some p) none))

private noncomputable def hdStrictCC_FOM {α : Type} (q₁ q₂ r w : α) :
    FOMFormula (hierDefLanguage k A) α :=
  FOMFormula.and
    (FOMFormula.not (FOMFormula.and (FOMFormula.eq q₁ r) (FOMFormula.eq q₂ w)))
    (FOMFormula.all (FOMFormula.imp (hdCtxCoversFOM (some q₁) (some q₂) none)
      (hdCtxCoversFOM (some r) (some w) none)))

private theorem realize_hdStrictSS_FOM {n : ℕ} {T : KOrderedTree k A n} (P : HierarchicalDef T)
    {α : Type} (q p : α) (env : α → Fin n) :
    (hdStrictSS_FOM (k := k) (A := A) q p).Realize (inst := P.toStructure) env ↔
      (Pattern.subtree (env q)).StrictSubpat T (.subtree (env p)) := by
  let _ := P.toStructure
  simp only [hdStrictSS_FOM, FOMFormula.realize_and, FOMFormula.realize_not, FOMFormula.realize_eq,
    FOMFormula.realize_all, FOMFormula.realize_imp, realize_hdAncFOM, Option.elim_some,
    Option.elim_none, Pattern.strictSubpat_iff, Pattern.subpat_iff, Pattern.covers_subtree, ne_eq,
    Pattern.subtree.injEq]
  exact and_comm

private theorem realize_hdStrictSC_FOM {n : ℕ} {T : KOrderedTree k A n} (P : HierarchicalDef T)
    {α : Type} (q r w : α) (env : α → Fin n) :
    (hdStrictSC_FOM (k := k) (A := A) q r w).Realize (inst := P.toStructure) env ↔
      (Pattern.subtree (env q)).StrictSubpat T (.context (env r) (env w)) := by
  let _ := P.toStructure
  simp only [hdStrictSC_FOM, FOMFormula.realize_all, FOMFormula.realize_imp, realize_hdAncFOM,
    realize_hdCtxCoversFOM, Option.elim_some, Option.elim_none, Pattern.strictSubpat_iff,
    Pattern.subpat_iff, Pattern.covers_subtree, ne_eq, reduceCtorEq, not_false_eq_true, and_true]

private theorem realize_hdStrictCS_FOM {n : ℕ} {T : KOrderedTree k A n} (P : HierarchicalDef T)
    {α : Type} (q₁ q₂ p : α) (env : α → Fin n) :
    (hdStrictCS_FOM (k := k) (A := A) q₁ q₂ p).Realize (inst := P.toStructure) env ↔
      (Pattern.context (env q₁) (env q₂)).StrictSubpat T (.subtree (env p)) := by
  let _ := P.toStructure
  simp only [hdStrictCS_FOM, FOMFormula.realize_all, FOMFormula.realize_imp, realize_hdAncFOM,
    realize_hdCtxCoversFOM, Option.elim_some, Option.elim_none, Pattern.strictSubpat_iff,
    Pattern.subpat_iff, Pattern.covers_subtree, ne_eq, reduceCtorEq, not_false_eq_true, and_true]

private theorem realize_hdStrictCC_FOM {n : ℕ} {T : KOrderedTree k A n} (P : HierarchicalDef T)
    {α : Type} (q₁ q₂ r w : α) (env : α → Fin n) :
    (hdStrictCC_FOM (k := k) (A := A) q₁ q₂ r w).Realize (inst := P.toStructure) env ↔
      (Pattern.context (env q₁) (env q₂)).StrictSubpat T (.context (env r) (env w)) := by
  let _ := P.toStructure
  simp only [hdStrictCC_FOM, FOMFormula.realize_and, FOMFormula.realize_not, FOMFormula.realize_eq,
    FOMFormula.realize_all, FOMFormula.realize_imp, realize_hdCtxCoversFOM, Option.elim_some,
    Option.elim_none, Pattern.strictSubpat_iff, Pattern.subpat_iff, ne_eq, Pattern.context.injEq]
  exact and_comm

/-- Formula expressing `v ∈ P.step1Anchors (.subtree p)` (assuming `.subtree p ∈ P.patterns`). -/
private noncomputable def hdInStep1AnchorsSubFOM {α : Type} (p v : α) :
    FOMFormula (hierDefLanguage k A) α :=
  FOMFormula.and (hdAncFOM p v)
    (FOMFormula.and
      (FOMFormula.not (FOMFormula.ex (FOMFormula.and (hdSubPatFOM none)
        (FOMFormula.and (hdStrictSS_FOM none (some p))
          (FOMFormula.and (hdAncFOM none (some v))
            (FOMFormula.not (FOMFormula.eq none (some v))))))))
      (FOMFormula.not (FOMFormula.ex (FOMFormula.ex (FOMFormula.and
        (hdCtxPatFOM (some none) none)
        (FOMFormula.and (hdStrictCS_FOM (some none) none (some (some p)))
          (FOMFormula.and (hdCtxCoversFOM (some none) none (some (some v)))
            (FOMFormula.not (FOMFormula.eq (some none) (some (some v)))))))))))

/-- Formula expressing `v ∈ P.step1Anchors (.context r w)` (assuming `.context r w ∈ P`). -/
private noncomputable def hdInStep1AnchorsCtxFOM {α : Type} (r w v : α) :
    FOMFormula (hierDefLanguage k A) α :=
  FOMFormula.and (hdCtxCoversFOM r w v)
    (FOMFormula.and
      (FOMFormula.not (FOMFormula.ex (FOMFormula.and (hdSubPatFOM none)
        (FOMFormula.and (hdStrictSC_FOM none (some r) (some w))
          (FOMFormula.and (hdAncFOM none (some v))
            (FOMFormula.not (FOMFormula.eq none (some v))))))))
      (FOMFormula.not (FOMFormula.ex (FOMFormula.ex (FOMFormula.and
        (hdCtxPatFOM (some none) none)
        (FOMFormula.and (hdStrictCC_FOM (some none) none (some (some r)) (some (some w)))
          (FOMFormula.and (hdCtxCoversFOM (some none) none (some (some v)))
            (FOMFormula.not (FOMFormula.eq (some none) (some (some v)))))))))))

private theorem realize_hdInStep1AnchorsSubFOM {n : ℕ} {T : KOrderedTree k A n}
    (P : HierarchicalDef T) {α : Type} (p v : α) (env : α → Fin n)
    (hp : Pattern.subtree (env p) ∈ P.patterns) :
    (hdInStep1AnchorsSubFOM (k := k) (A := A) p v).Realize (inst := P.toStructure) env ↔
      env v ∈ P.step1Anchors (.subtree (env p)) := by
  let _ := P.toStructure
  simp only [hdInStep1AnchorsSubFOM, FOMFormula.realize_and, FOMFormula.realize_not,
    FOMFormula.realize_ex, FOMFormula.realize_eq, realize_hdAncFOM, realize_hdSubPatFOM,
    realize_hdCtxPatFOM, realize_hdCtxCoversFOM, realize_hdStrictSS_FOM, realize_hdStrictCS_FOM,
    Option.elim_some, Option.elim_none]
  constructor
  · rintro ⟨hpv, hns, hnc⟩
    refine (P.mem_step1Anchors_iff_no_strict_cover hp hpv).mpr fun ⟨q, hqP, hqlt, hqv, hne⟩ => ?_
    cases q with
    | subtree a => exact hns ⟨a, hqP, hqlt, hqv, hne⟩
    | context a b => exact hnc ⟨a, b, hqP, hqlt, hqv, hne⟩
  · intro hvA
    have hpv : (Pattern.subtree (env p)).Covers T (env v) := P.covers_of_mem_step1Anchors hvA
    have hno := (P.mem_step1Anchors_iff_no_strict_cover hp hpv).mp hvA
    exact ⟨hpv, fun ⟨a, hP, hlt, hc, hne⟩ => hno ⟨.subtree a, hP, hlt, hc, hne⟩,
      fun ⟨a, b, hP, hlt, hc, hne⟩ => hno ⟨.context a b, hP, hlt, hc, hne⟩⟩

private theorem realize_hdInStep1AnchorsCtxFOM {n : ℕ} {T : KOrderedTree k A n}
    (P : HierarchicalDef T) {α : Type} (r w v : α) (env : α → Fin n)
    (hp : Pattern.context (env r) (env w) ∈ P.patterns) :
    (hdInStep1AnchorsCtxFOM (k := k) (A := A) r w v).Realize (inst := P.toStructure) env ↔
      env v ∈ P.step1Anchors (.context (env r) (env w)) := by
  let _ := P.toStructure
  simp only [hdInStep1AnchorsCtxFOM, FOMFormula.realize_and, FOMFormula.realize_not,
    FOMFormula.realize_ex, FOMFormula.realize_eq, realize_hdAncFOM, realize_hdSubPatFOM,
    realize_hdCtxPatFOM, realize_hdCtxCoversFOM, realize_hdStrictSC_FOM, realize_hdStrictCC_FOM,
    Option.elim_some, Option.elim_none]
  constructor
  · rintro ⟨hpv, hns, hnc⟩
    refine (P.mem_step1Anchors_iff_no_strict_cover hp hpv).mpr fun ⟨q, hqP, hqlt, hqv, hne⟩ => ?_
    cases q with
    | subtree a => exact hns ⟨a, hqP, hqlt, hqv, hne⟩
    | context a b => exact hnc ⟨a, b, hqP, hqlt, hqv, hne⟩
  · intro hvA
    have hpv : (Pattern.context (env r) (env w)).Covers T (env v) :=
      P.covers_of_mem_step1Anchors hvA
    have hno := (P.mem_step1Anchors_iff_no_strict_cover hp hpv).mp hvA
    exact ⟨hpv, fun ⟨a, hP, hlt, hc, hne⟩ => hno ⟨.subtree a, hP, hlt, hc, hne⟩,
      fun ⟨a, b, hP, hlt, hc, hne⟩ => hno ⟨.context a b, hP, hlt, hc, hne⟩⟩

/-- 1-dimensional FO interpretation implementing Step 1 (`P ↦ P.refineStep1`). -/
noncomputable def refineStep1Interp (k : ℕ) (A : Type*) :
    FOMInterp (hierDefLanguage k A) (hierDefLanguage k A) 1 where
  domain := .top
  rel {r} R := match r, R with
    | _, .edge d => hdEdgeFOM d (0, 0) (1, 0)
    | _, .label a => hdLabelFOM a (0, 0)
    | _, .anc => hdAncFOM (0, 0) (1, 0)
    | _, .subPat =>
        FOMFormula.or (hdSubPatFOM (0, 0))
          (FOMFormula.or
            (FOMFormula.ex (FOMFormula.and (hdSubPatFOM none)
              (hdInStep1AnchorsSubFOM none (some (0, 0)))))
            (FOMFormula.ex (FOMFormula.ex (FOMFormula.and (hdCtxPatFOM (some none) none)
              (FOMFormula.and (hdInStep1AnchorsCtxFOM (some none) none (some (some (0, 0))))
                (FOMFormula.not (hdAncFOM (some (some (0, 0))) none)))))))
    | _, .ctxPat =>
        FOMFormula.or (hdCtxPatFOM (0, 0) (1, 0))
          (FOMFormula.ex (FOMFormula.and (hdCtxPatFOM none (some (1, 0)))
            (FOMFormula.and (hdInStep1AnchorsCtxFOM none (some (1, 0)) (some (0, 0)))
              (hdAncFOM (some (0, 0)) (some (1, 0))))))

theorem refineStep1Interp_map {n : ℕ} {T : KOrderedTree k A n} (P : HierarchicalDef T) :
    ∃ hpos : 0 < (refineStep1Interp k A).card P.toOrderedStruct,
      (refineStep1Interp k A).mapOfPos P.toOrderedStruct hpos = P.refineStep1.toOrderedStruct := by
  let _ : (hierDefLanguage k A).Structure (Fin n) := P.toStructure
  obtain ⟨hc, hunr⟩ := FOMInterp.unrank_eq_of_strictMono (I := refineStep1Interp k A)
    (M := P.toOrderedStruct)
    (fun i _ => i)
    (fun _ => by simp [refineStep1Interp])
    (fun x _ => ⟨x 0, funext fun j => congrArg x (Subsingleton.elim 0 j)⟩)
    (fun _ _ h => by simpa [Cslib.Logic.FO.Ordered.lexRank_apply] using h)
  have hc' : (refineStep1Interp k A).card P.toOrderedStruct = n := hc
  refine ⟨hc'.symm ▸ T.size_pos, OrderedStruct.ext hc' fun {r} R x => ?_⟩
  let x' : Fin r → Fin n := fun p => Fin.cast hc' (x p)
  let env : Fin r × Fin 1 → Fin n :=
    fun p => (refineStep1Interp k A).unrank P.toOrderedStruct (x p.1) p.2
  have hux : ∀ p : Fin r, env (p, 0) = x' p := fun p => congrFun (hunr (x p)) 0
  cases R with
  | edge d =>
      change @FOMFormula.Realize (hierDefLanguage k A) _ n P.toStructure
        (hdEdgeFOM d (0, 0) (1, 0)) env ↔ T.succ (x' 0) d = some (x' 1)
      simp only [realize_hdEdgeFOM, hux]
  | label a =>
      change @FOMFormula.Realize (hierDefLanguage k A) _ n P.toStructure
        (hdLabelFOM a (0, 0)) env ↔ T.label (x' 0) a
      simp only [realize_hdLabelFOM, hux]
  | anc =>
      change @FOMFormula.Realize (hierDefLanguage k A) _ n P.toStructure
        (hdAncFOM (0, 0) (1, 0)) env ↔ T.Anc (x' 0) (x' 1)
      simp only [realize_hdAncFOM, hux]
  | subPat =>
      change @FOMFormula.Realize (hierDefLanguage k A) _ n P.toStructure
        (FOMFormula.or (hdSubPatFOM (0, 0))
          (FOMFormula.or
            (FOMFormula.ex (FOMFormula.and (hdSubPatFOM none)
              (hdInStep1AnchorsSubFOM none (some (0, 0)))))
            (FOMFormula.ex (FOMFormula.ex (FOMFormula.and (hdCtxPatFOM (some none) none)
              (FOMFormula.and (hdInStep1AnchorsCtxFOM (some none) none (some (some (0, 0))))
                (FOMFormula.not (hdAncFOM (some (some (0, 0))) none)))))))) env ↔
        Pattern.subtree (x' 0) ∈ P.refineStep1.patterns
      rw [P.mem_refineStep1_patterns]
      simp only [FOMFormula.realize_or, FOMFormula.realize_ex,
        FOMFormula.realize_and, FOMFormula.realize_not, realize_hdSubPatFOM, realize_hdCtxPatFOM,
        realize_hdAncFOM, Option.elim_some, Option.elim_none, hux]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro (⟨p, hp, hvA⟩ | ⟨r, w, hp, hvA, hna⟩)
        · have hvA' : x' 0 ∈ P.step1Anchors (.subtree p) := by
            have h := (realize_hdInStep1AnchorsSubFOM P none (some (0, 0))
              (Option.elim · p env) hp).mp hvA
            simpa [hux] using h
          exact ⟨.subtree p, hp, x' 0, hvA', rfl⟩
        · have hvA' : x' 0 ∈ P.step1Anchors (.context r w) := by
            have h := (realize_hdInStep1AnchorsCtxFOM P (some none) none (some (some (0, 0)))
              (Option.elim · w (Option.elim · r env)) hp).mp hvA
            simpa [hux] using h
          exact ⟨.context r w, hp, x' 0, hvA', by
            simp [KOrderedTree.maxSubpatArb_context, hna]⟩
      · rintro ⟨p, hp, v, hvA, heq⟩
        cases p with
        | subtree a =>
            simp only [KOrderedTree.maxSubpatArb_subtree, Pattern.subtree.injEq] at heq
            subst heq
            left
            refine ⟨a, hp, ?_⟩
            have h := (realize_hdInStep1AnchorsSubFOM P none (some (0, 0))
              (Option.elim · a env) hp).mpr (by simpa [hux] using hvA)
            exact h
        | context a b =>
            simp only [KOrderedTree.maxSubpatArb_context] at heq
            by_cases hvb : T.Anc v b
            · simp [hvb] at heq
            · simp only [hvb, ↓reduceIte, Pattern.subtree.injEq] at heq
              subst heq
              right
              refine ⟨a, b, hp, ?_, hvb⟩
              have h := (realize_hdInStep1AnchorsCtxFOM P (some none) none (some (some (0, 0)))
                (Option.elim · b (Option.elim · a env)) hp).mpr (by simpa [hux] using hvA)
              exact h
  | ctxPat =>
      change @FOMFormula.Realize (hierDefLanguage k A) _ n P.toStructure
        (FOMFormula.or (hdCtxPatFOM (0, 0) (1, 0))
          (FOMFormula.ex (FOMFormula.and (hdCtxPatFOM none (some (1, 0)))
            (FOMFormula.and (hdInStep1AnchorsCtxFOM none (some (1, 0)) (some (0, 0)))
              (hdAncFOM (some (0, 0)) (some (1, 0))))))) env ↔
        Pattern.context (x' 0) (x' 1) ∈ P.refineStep1.patterns
      rw [P.mem_refineStep1_patterns]
      simp only [FOMFormula.realize_or, FOMFormula.realize_ex,
        FOMFormula.realize_and, realize_hdCtxPatFOM, realize_hdAncFOM, Option.elim_some,
        Option.elim_none, hux]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨r, hp, hvA, hanc⟩
        have hvA' : x' 0 ∈ P.step1Anchors (.context r (x' 1)) := by
          have h := (realize_hdInStep1AnchorsCtxFOM P none (some (1, 0)) (some (0, 0))
            (Option.elim · r env) (by simpa [hux] using hp)).mp hvA
          simpa [hux] using h
        exact ⟨.context r (x' 1), hp, x' 0, hvA', by
          simp [KOrderedTree.maxSubpatArb_context, hanc]⟩
      · rintro ⟨p, hp, v, hvA, heq⟩
        cases p with
        | subtree a => simp [KOrderedTree.maxSubpatArb_subtree] at heq
        | context a b =>
            simp only [KOrderedTree.maxSubpatArb_context] at heq
            by_cases hvb : T.Anc v b
            · simp only [hvb, ↓reduceIte, Pattern.context.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              refine ⟨a, hp, ?_, hvb⟩
              exact (realize_hdInStep1AnchorsCtxFOM P none (some (1, 0)) (some (0, 0))
                (Option.elim · a env) (by simpa [hux] using hp)).mpr (by simpa [hux] using hvA)
            · simp [hvb] at heq

/-- Formula expressing `P₁.DirectSubpat (.context q₁ q₂) (.context r w)`. -/
private noncomputable def hdDirectSubpatCC_FOM {α : Type} (q₁ q₂ r w : α) :
    FOMFormula (hierDefLanguage k A) α :=
  FOMFormula.and (hdCtxPatFOM q₁ q₂)
    (FOMFormula.and (hdCtxPatFOM r w)
      (FOMFormula.and (hdStrictCC_FOM q₁ q₂ r w)
        (FOMFormula.and
          (FOMFormula.not (FOMFormula.ex (FOMFormula.and (hdSubPatFOM none)
            (FOMFormula.and (hdStrictCS_FOM (some q₁) (some q₂) none)
              (hdStrictSC_FOM none (some r) (some w))))))
          (FOMFormula.not (FOMFormula.ex (FOMFormula.ex
            (FOMFormula.and (hdCtxPatFOM (some none) none)
              (FOMFormula.and
                (hdStrictCC_FOM (some (some q₁)) (some (some q₂)) (some none) none)
                (hdStrictCC_FOM (some none) none (some (some r)) (some (some w)))))))))))

private theorem realize_hdDirectSubpatCC_FOM {n : ℕ} {T : KOrderedTree k A n}
    (P₁ : HierarchicalDef T) {α : Type} (q₁ q₂ r w : α) (env : α → Fin n) :
    (hdDirectSubpatCC_FOM (k := k) (A := A) q₁ q₂ r w).Realize (inst := P₁.toStructure) env ↔
      P₁.DirectSubpat (.context (env q₁) (env q₂)) (.context (env r) (env w)) := by
  let _ := P₁.toStructure
  simp only [hdDirectSubpatCC_FOM, FOMFormula.realize_and, FOMFormula.realize_not,
    FOMFormula.realize_ex, realize_hdCtxPatFOM, realize_hdSubPatFOM, realize_hdStrictCC_FOM,
    realize_hdStrictCS_FOM, realize_hdStrictSC_FOM, Option.elim_some, Option.elim_none,
    HierarchicalDef.directSubpat_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩))
  · rintro ⟨hns, hnc⟩ s hsP hqs hsp
    cases s with
    | subtree a => exact hns ⟨a, hsP, hqs, hsp⟩
    | context a b => exact hnc ⟨a, b, hsP, hqs, hsp⟩
  · intro hall
    exact ⟨fun ⟨a, hP, h1, h2⟩ => hall (.subtree a) hP h1 h2,
      fun ⟨a, b, hP, h1, h2⟩ => hall (.context a b) hP h1 h2⟩

/-- Formula expressing `v ∈ P₁.boundary (.context r w)` (assuming `.context r w ∈ P₁`). -/
private noncomputable def hdInBoundaryCtxFOM {α : Type} (r w v : α) :
    FOMFormula (hierDefLanguage k A) α :=
  FOMFormula.and (hdCtxCoversFOM r w v)
    (FOMFormula.and
      (FOMFormula.not (FOMFormula.ex (FOMFormula.and (hdSubPatFOM none)
        (FOMFormula.and (hdStrictSC_FOM none (some r) (some w))
          (hdAncFOM none (some v))))))
      (FOMFormula.not (FOMFormula.ex (FOMFormula.ex (FOMFormula.and
        (hdCtxPatFOM (some none) none)
        (FOMFormula.and (hdStrictCC_FOM (some none) none (some (some r)) (some (some w)))
          (hdCtxCoversFOM (some none) none (some (some v)))))))))

private theorem realize_hdInBoundaryCtxFOM {n : ℕ} {T : KOrderedTree k A n}
    (P₁ : HierarchicalDef T) {α : Type} (r w v : α) (env : α → Fin n)
    (hp : Pattern.context (env r) (env w) ∈ P₁.patterns) :
    (hdInBoundaryCtxFOM (k := k) (A := A) r w v).Realize (inst := P₁.toStructure) env ↔
      env v ∈ P₁.boundary (.context (env r) (env w)) := by
  let _ := P₁.toStructure
  simp only [hdInBoundaryCtxFOM, FOMFormula.realize_and, FOMFormula.realize_not,
    FOMFormula.realize_ex, realize_hdCtxCoversFOM, realize_hdSubPatFOM, realize_hdCtxPatFOM,
    realize_hdAncFOM, realize_hdStrictSC_FOM, realize_hdStrictCC_FOM, Option.elim_some,
    Option.elim_none, P₁.mem_boundary]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨hns, hnc⟩ q hqp hqv
    cases q with
    | subtree a => exact hns ⟨a, hqp.1, hqp.2.2.1, hqv⟩
    | context a b => exact hnc ⟨a, b, hqp.1, hqp.2.2.1, hqv⟩
  · intro hno
    refine ⟨fun ⟨a, hP, hlt, hcov⟩ => ?_, fun ⟨a, b, hP, hlt, hcov⟩ => ?_⟩
    · obtain ⟨q, hqp, haq⟩ := P₁.exists_directSubpat_of_strictSubpat hP hp hlt
      exact hno q hqp (haq _ hcov)
    · obtain ⟨q, hqp, haq⟩ := P₁.exists_directSubpat_of_strictSubpat hP hp hlt
      exact hno q hqp (haq _ hcov)

/-- Formula expressing `P₁.Step2Edge v v'` in `hierDefLanguage k A`. -/
private noncomputable def hdStep2EdgeFOM {α : Type} (v v' : α) :
    FOMFormula (hierDefLanguage k A) α :=
  FOMFormula.ex (FOMFormula.and (hdCtxPatFOM (some v) none)
    (FOMFormula.and (hdDirectSubpatCC_FOM (some v') none (some v) none)
      (FOMFormula.and (FOMFormula.iOr fun d : Fin k => hdEdgeFOM d (some v) (some v'))
        (hdInBoundaryCtxFOM (some v) none (some v)))))

private theorem realize_hdStep2EdgeFOM {n : ℕ} {T : KOrderedTree k A n}
    (P₁ : HierarchicalDef T) {α : Type} (v v' : α) (env : α → Fin n) :
    (hdStep2EdgeFOM (k := k) (A := A) v v').Realize (inst := P₁.toStructure) env ↔
      P₁.Step2Edge (env v) (env v') := by
  let _ := P₁.toStructure
  simp only [hdStep2EdgeFOM, FOMFormula.realize_ex, FOMFormula.realize_and, FOMFormula.realize_iOr,
    realize_hdCtxPatFOM, realize_hdDirectSubpatCC_FOM, realize_hdEdgeFOM, Option.elim_some,
    Option.elim_none, HierarchicalDef.step2Edge_iff, KOrderedGraph.edge_iff]
  exact exists_congr fun w => and_congr_right fun hpw =>
    and_congr Iff.rfl (and_congr Iff.rfl
      (realize_hdInBoundaryCtxFOM P₁ (some v) none (some v) (Option.elim · w env) hpw))

/-- 1-dimensional FO interpretation implementing Step 2 (`P₁ ↦ P₁.refineStep2`). -/
noncomputable def refineStep2Interp (k : ℕ) (A : Type*) :
    FOMInterp (hierDefLanguage k A) (hierDefLanguage k A) 1 where
  domain := .top
  rel {r} R := match r, R with
    | _, .edge d => hdEdgeFOM d (0, 0) (1, 0)
    | _, .label a => hdLabelFOM a (0, 0)
    | _, .anc => hdAncFOM (0, 0) (1, 0)
    | _, .subPat => hdSubPatFOM (0, 0)
    | _, .ctxPat => FOMFormula.or (hdCtxPatFOM (0, 0) (1, 0)) (hdStep2EdgeFOM (0, 0) (1, 0))

theorem refineStep2Interp_map {n : ℕ} {T : KOrderedTree k A n} (P₁ : HierarchicalDef T) :
    ∃ hpos : 0 < (refineStep2Interp k A).card P₁.toOrderedStruct,
      (refineStep2Interp k A).mapOfPos P₁.toOrderedStruct hpos =
        P₁.refineStep2.toOrderedStruct := by
  let _ : (hierDefLanguage k A).Structure (Fin n) := P₁.toStructure
  obtain ⟨hc, hunr⟩ := FOMInterp.unrank_eq_of_strictMono (I := refineStep2Interp k A)
    (M := P₁.toOrderedStruct)
    (fun i _ => i)
    (fun _ => by simp [refineStep2Interp])
    (fun x _ => ⟨x 0, funext fun j => congrArg x (Subsingleton.elim 0 j)⟩)
    (fun _ _ h => by simpa [Cslib.Logic.FO.Ordered.lexRank_apply] using h)
  have hc' : (refineStep2Interp k A).card P₁.toOrderedStruct = n := hc
  refine ⟨hc'.symm ▸ T.size_pos, OrderedStruct.ext hc' fun {r} R x => ?_⟩
  let x' : Fin r → Fin n := fun p => Fin.cast hc' (x p)
  let env : Fin r × Fin 1 → Fin n :=
    fun p => (refineStep2Interp k A).unrank P₁.toOrderedStruct (x p.1) p.2
  have hux : ∀ p : Fin r, env (p, 0) = x' p := fun p => congrFun (hunr (x p)) 0
  cases R with
  | edge d =>
      change @FOMFormula.Realize (hierDefLanguage k A) _ n P₁.toStructure
        (hdEdgeFOM d (0, 0) (1, 0)) env ↔ T.succ (x' 0) d = some (x' 1)
      simp only [realize_hdEdgeFOM, hux]
  | label a =>
      change @FOMFormula.Realize (hierDefLanguage k A) _ n P₁.toStructure
        (hdLabelFOM a (0, 0)) env ↔ T.label (x' 0) a
      simp only [realize_hdLabelFOM, hux]
  | anc =>
      change @FOMFormula.Realize (hierDefLanguage k A) _ n P₁.toStructure
        (hdAncFOM (0, 0) (1, 0)) env ↔ T.Anc (x' 0) (x' 1)
      simp only [realize_hdAncFOM, hux]
  | subPat =>
      change @FOMFormula.Realize (hierDefLanguage k A) _ n P₁.toStructure
        (hdSubPatFOM (0, 0)) env ↔ Pattern.subtree (x' 0) ∈ P₁.refineStep2.patterns
      rw [P₁.mem_refineStep2_patterns]
      simp only [realize_hdSubPatFOM, hux, reduceCtorEq, false_and, exists_false, or_false]
  | ctxPat =>
      change @FOMFormula.Realize (hierDefLanguage k A) _ n P₁.toStructure
        (FOMFormula.or (hdCtxPatFOM (0, 0) (1, 0)) (hdStep2EdgeFOM (0, 0) (1, 0))) env ↔
        Pattern.context (x' 0) (x' 1) ∈ P₁.refineStep2.patterns
      rw [P₁.mem_refineStep2_patterns]
      simp only [FOMFormula.realize_or, realize_hdCtxPatFOM, realize_hdStep2EdgeFOM, hux,
        Pattern.context.injEq]
      refine or_congr Iff.rfl ⟨fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩, ?_⟩
      rintro ⟨a, b, ⟨rfl, rfl⟩, h⟩; exact h

/-! ### Theorem 4.6 (`thm:hierarchical-def`): Normal-form hierarchical definition in FOM -/

/-- Canonical normal-form hierarchical definition of an arbitrary `k`-ordered tree `T` over a
finite alphabet `A` (Section 4.4 / Theorem 4.6). -/
noncomputable def KOrderedTree.arbNormalFormHierDef [Fintype A] {n : ℕ}
    (T : KOrderedTree k A n) : HierarchicalDef T :=
  T.arbSmallHierDef.toNormalForm

/-- **Theorem 4.6 (`thm:hierarchical-def`)**: For every `k : ℕ` and finite label alphabet `A`,
there is an FOM-computable function mapping every `k`-ordered tree `T` of size `n` (in ancestor
representation) to a normal-form hierarchical definition `(T, P)` of depth `O(log n)` and
`O(n / log n)` inequivalent patterns. -/
theorem normalFormHierDef_fomComputable (k : ℕ) (A : Type*) [Fintype A] :
    FOMComputableOn
      (fun M : OrderedStruct (treeAncLanguage k A) =>
        ∃ T : KOrderedTree k A M.size, M = T.toAncOrderedStruct)
      (fun _M hM => (Classical.choose hM).arbNormalFormHierDef.toOrderedStruct) ∧
    (∃ C_d C_s : ℕ, ∀ {n : ℕ} (T : KOrderedTree k A n),
      T.arbNormalFormHierDef.IsNormalForm ∧
      T.arbNormalFormHierDef.depth ≤ C_d * (Nat.log 2 n + 1) ∧
      T.arbNormalFormHierDef.inequivCount ≤ C_s * (n / max 1 (Nat.log 2 n))) := by
  obtain ⟨hSmallFOM, C_d, C_w, C_s, hSmallB⟩ := smallHierDef_arb_fomComputable k A
  -- Step 1 FOM computability on all hierarchical definitions
  let Q_hd : OrderedStruct (hierDefLanguage k A) → Prop :=
    fun N => ∃ (T : KOrderedTree k A N.size) (P : HierarchicalDef T), N = P.toOrderedStruct
  have hStep1 : FOMComputableOn Q_hd (fun _N hN =>
      (Classical.choose (Classical.choose_spec hN)).refineStep1.toOrderedStruct) :=
    FOMComputableOn.of_interp (refineStep1Interp k A)
      (fun N hN => by
        have hNeq := Classical.choose_spec (Classical.choose_spec hN)
        rw [hNeq]
        exact (refineStep1Interp_map (Classical.choose (Classical.choose_spec hN))).1)
      (fun N hN => by
        have hNeq := Classical.choose_spec (Classical.choose_spec hN)
        obtain ⟨hpos', hmap'⟩ := refineStep1Interp_map (Classical.choose (Classical.choose_spec hN))
        have hcast : ∀ {N₁ N₂ : OrderedStruct (hierDefLanguage k A)} (h : N₁ = N₂)
            (h1 : 0 < (refineStep1Interp k A).card N₁)
            (h2 : 0 < (refineStep1Interp k A).card N₂),
            (refineStep1Interp k A).mapOfPos N₁ h1 = (refineStep1Interp k A).mapOfPos N₂ h2 := by
          rintro _ _ rfl _ _; rfl
        exact (hcast hNeq _ hpos').trans hmap')
  have hStep2 : FOMComputableOn Q_hd (fun _N hN =>
      (Classical.choose (Classical.choose_spec hN)).refineStep2.toOrderedStruct) :=
    FOMComputableOn.of_interp (refineStep2Interp k A)
      (fun N hN => by
        have hNeq := Classical.choose_spec (Classical.choose_spec hN)
        rw [hNeq]
        exact (refineStep2Interp_map (Classical.choose (Classical.choose_spec hN))).1)
      (fun N hN => by
        have hNeq := Classical.choose_spec (Classical.choose_spec hN)
        obtain ⟨hpos', hmap'⟩ := refineStep2Interp_map (Classical.choose (Classical.choose_spec hN))
        have hcast : ∀ {N₁ N₂ : OrderedStruct (hierDefLanguage k A)} (h : N₁ = N₂)
            (h1 : 0 < (refineStep2Interp k A).card N₁)
            (h2 : 0 < (refineStep2Interp k A).card N₂),
            (refineStep2Interp k A).mapOfPos N₁ h1 = (refineStep2Interp k A).mapOfPos N₂ h2 := by
          rintro _ _ rfl _ _; rfl
        exact (hcast hNeq _ hpos').trans hmap')
  -- Compose `smallHierDef_arb_fomComputable` ∘ `hStep1` ∘ `hStep2`
  have hAfter1 : FOMComputableOn
      (fun M : OrderedStruct (treeAncLanguage k A) =>
        ∃ T : KOrderedTree k A M.size, M = T.toAncOrderedStruct)
      (fun _M hM => (Classical.choose hM).arbSmallHierDef.refineStep1.toOrderedStruct) := by
    have hcomp := hSmallFOM.comp (Q := Q_hd)
      (fun _M hM => ⟨Classical.choose hM, (Classical.choose hM).arbSmallHierDef, rfl⟩)
      hStep1
    obtain ⟨d, I, hI, hmap⟩ := hcomp
    refine ⟨d, I, hI, fun M hM => (hmap M hM).trans ?_⟩
    set T := Classical.choose hM
    have hQ : Q_hd T.arbSmallHierDef.toOrderedStruct := ⟨T, T.arbSmallHierDef, rfl⟩
    have hEq := Classical.choose_spec (Classical.choose_spec hQ)
    obtain ⟨hpos1, hmap1⟩ := refineStep1Interp_map (Classical.choose (Classical.choose_spec hQ))
    obtain ⟨hpos2, hmap2⟩ := refineStep1Interp_map T.arbSmallHierDef
    have hcast : ∀ {N₁ N₂ : OrderedStruct (hierDefLanguage k A)} (h : N₁ = N₂)
        (h1 : 0 < (refineStep1Interp k A).card N₁) (h2 : 0 < (refineStep1Interp k A).card N₂),
        (refineStep1Interp k A).mapOfPos N₁ h1 = (refineStep1Interp k A).mapOfPos N₂ h2 := by
      rintro _ _ rfl _ _; rfl
    exact hmap1.symm.trans ((hcast hEq.symm hpos1 hpos2).trans hmap2)
  have hAfter2 : FOMComputableOn
      (fun M : OrderedStruct (treeAncLanguage k A) =>
        ∃ T : KOrderedTree k A M.size, M = T.toAncOrderedStruct)
      (fun _M hM => (Classical.choose hM).arbNormalFormHierDef.toOrderedStruct) := by
    have hcomp := hAfter1.comp (Q := Q_hd)
      (fun _M hM => ⟨Classical.choose hM, (Classical.choose hM).arbSmallHierDef.refineStep1, rfl⟩)
      hStep2
    obtain ⟨d, I, hI, hmap⟩ := hcomp
    refine ⟨d, I, hI, fun M hM => (hmap M hM).trans ?_⟩
    set T := Classical.choose hM
    have hQ : Q_hd T.arbSmallHierDef.refineStep1.toOrderedStruct :=
      ⟨T, T.arbSmallHierDef.refineStep1, rfl⟩
    have hEq := Classical.choose_spec (Classical.choose_spec hQ)
    obtain ⟨hpos1, hmap1⟩ := refineStep2Interp_map (Classical.choose (Classical.choose_spec hQ))
    obtain ⟨hpos2, hmap2⟩ := refineStep2Interp_map T.arbSmallHierDef.refineStep1
    have hcast : ∀ {N₁ N₂ : OrderedStruct (hierDefLanguage k A)} (h : N₁ = N₂)
        (h1 : 0 < (refineStep2Interp k A).card N₁) (h2 : 0 < (refineStep2Interp k A).card N₂),
        (refineStep2Interp k A).mapOfPos N₁ h1 = (refineStep2Interp k A).mapOfPos N₂ h2 := by
      rintro _ _ rfl _ _; rfl
    exact hmap1.symm.trans ((hcast hEq.symm hpos1 hpos2).trans hmap2)
  refine ⟨hAfter2, 2 * (C_w + 1) * C_d + 2 * C_w + 1, 2 * (C_w + 1) * C_s, fun {n} T => ?_⟩
  obtain ⟨hd, hw, hi⟩ := hSmallB T
  refine ⟨T.arbSmallHierDef.toNormalForm_isNormalForm, ?_, ?_⟩
  · have h1 := T.arbSmallHierDef.toNormalForm_depth_le
    have h2 : (T.arbSmallHierDef.width + 1) * T.arbSmallHierDef.depth ≤
        (C_w + 1) * (C_d * (Nat.log 2 n + 1)) :=
      Nat.mul_le_mul (Nat.add_le_add_right hw 1) hd
    have hlog1 : 1 ≤ Nat.log 2 n + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have h3 : 2 * C_w + 1 ≤ (2 * C_w + 1) * (Nat.log 2 n + 1) := by nlinarith
    calc T.arbNormalFormHierDef.depth
        ≤ 2 * ((T.arbSmallHierDef.width + 1) * T.arbSmallHierDef.depth +
            T.arbSmallHierDef.width) + 1 := h1
      _ ≤ 2 * ((C_w + 1) * (C_d * (Nat.log 2 n + 1)) + C_w) + 1 := by omega
      _ = 2 * (C_w + 1) * C_d * (Nat.log 2 n + 1) + (2 * C_w + 1) := by ring
      _ ≤ 2 * (C_w + 1) * C_d * (Nat.log 2 n + 1) +
            (2 * C_w + 1) * (Nat.log 2 n + 1) := Nat.add_le_add_left h3 _
      _ = (2 * (C_w + 1) * C_d + 2 * C_w + 1) * (Nat.log 2 n + 1) := by ring
  · have h1 := T.arbSmallHierDef.toNormalForm_inequivCount_le
    have h2 : 2 * (T.arbSmallHierDef.width + 1) * T.arbSmallHierDef.inequivCount ≤
        2 * (C_w + 1) * (C_s * (n / max 1 (Nat.log 2 n))) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hw 1)) hi
    calc T.arbNormalFormHierDef.inequivCount
        ≤ 2 * (T.arbSmallHierDef.width + 1) * T.arbSmallHierDef.inequivCount := h1
      _ ≤ 2 * (C_w + 1) * (C_s * (n / max 1 (Nat.log 2 n))) := h2
      _ = 2 * (C_w + 1) * C_s * (n / max 1 (Nat.log 2 n)) := by ring

end NormalFormFOM

end Papers.arxiv_1704_08705
