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

public import Papers.arxiv_1704_08705.NormalFormHierDefFOM
public import Papers.arxiv_1704_08705.TSLPTranslation
public import Papers.arxiv_1704_08705.MinDag
public import Papers.arxiv_1704_08705.ECUnfold
public import Papers.arxiv_1704_08705.BinaryWordFOM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Universal Tree Balancing Theorems (Section 5: Theorems 5.2, 5.4, and 5.5)

Completes Section 5 of `arXiv:1704.08705`:

* `hierDefToTSLPTreeInterp`: 2-dimensional pure first-order interpretation mapping any normal-form
  hierarchical definition `(T, P)` of a ranked term tree `T` to its TSLP tree `P.tslpTree` in
  ancestor representation.
* `Term.balancedTSLPTree`, `Term.balancedTSLP`, `Term.balancedTerm`, and
  `Term.balancedTSLPTree_fomComputable`.
* **Theorem 5.2 (`thm:main-tslp`)** (`universal_tree_balancing_tslp`,
  `universal_tree_balancing_tslp_tc0`): for every finite ranked alphabet `Σ`, one can compute in
  FOM (hence DLOGTIME-uniform `TC⁰`) from a term `t ∈ T(Σ)` of size `n` a normal-form TSLP
  `t.balancedTSLP` (a copy-free circuit over `𝒜(Σ)` in EC-representation) evaluating to `t`, of
  size `O(n / log n)` and depth `O(log n)`.
* **Theorem 5.4 (`thm:main-algebra`)** (`universal_tree_balancing_algebra`,
  `universal_tree_balancing_algebra_tc0`): for every algebra `𝒜` over `Σ`, the same FOM / `TC⁰`
  balanced circuit evaluates in `ℱ(𝒜)` to `t.eval 𝒜`, with size `O(n / log n)` and depth
  `O(log n)`.
* **Theorem 5.5 (`thm:main-algebra-term`)** (`universal_tree_balancing_term`,
  `universal_tree_balancing_term_tc0`): for every algebra `𝒜` over `Σ`, one can compute in FOM
  (hence DLOGTIME-uniform `TC⁰`) from `t ∈ T(Σ)` of size `n` an equivalent term `t.balancedTerm`
  over `ℱ(𝒜)` of depth `O(log n)`.
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.FO.Ordered (lexRank lexRank_apply lexRank_lt_iff)
open Cslib.Logic.WordMSO (wordLanguage)

/-! ### Pair-encoded pattern FO formulas on `hierDefLanguage` -/

section HierDefToTSLPTree

variable {σ : RankedAlphabet}

/-- Decode a vertex pair `(v, w)` as `.subtree v` if `v = w` and `.context v w` if `v ≠ w`. -/
@[expose] def pairPat {n : ℕ} (v w : Fin n) : Pattern n :=
  if v = w then .subtree v else .context v w

theorem pairPat_inj {n : ℕ} {v₁ w₁ v₂ w₂ : Fin n} :
    pairPat v₁ w₁ = pairPat v₂ w₂ ↔ v₁ = v₂ ∧ w₁ = w₂ := by
  unfold pairPat
  by_cases h1 : v₁ = w₁ <;> by_cases h2 : v₂ = w₂
  · subst h1; subst h2; simp
  · subst h1; simp only [↓reduceIte, h2, reduceCtorEq, false_iff]
    rintro ⟨rfl, rfl⟩; exact h2 rfl
  · subst h2; simp only [h1, ↓reduceIte, reduceCtorEq, false_iff]
    rintro ⟨rfl, rfl⟩; exact h1 rfl
  · simp [h1, h2]

theorem pairPat_toPair {k n : ℕ} {A : Type*} {T : KOrderedTree k A n}
    {p : Pattern n} (hv : p.IsValid T) :
    pairPat p.toPair.1 p.toPair.2 = p := by
  cases p with
  | subtree v => simp [Pattern.toPair_subtree, pairPat]
  | context v w =>
      have hne : v ≠ w := fun h => T.properAnc_irrefl v (h ▸ hv)
      simp [Pattern.toPair_context, pairPat, hne]

private noncomputable def hdPairInDomFOM {k : ℕ} {A : Type*} {α : Type} (v w : α) :
    FOMFormula (hierDefLanguage k A) α :=
  FOMFormula.or
    (FOMFormula.and (FOMFormula.eq v w) (hdSubPatFOM v))
    (FOMFormula.and (FOMFormula.not (FOMFormula.eq v w)) (hdCtxPatFOM v w))

private theorem realize_hdPairInDomFOM {k n : ℕ} {A : Type*} {T : KOrderedTree k A n}
    (P : HierarchicalDef T) {α : Type} (v w : α) (env : α → Fin n) :
    (hdPairInDomFOM (k := k) (A := A) v w).Realize (inst := P.toStructure) env ↔
      pairPat (env v) (env w) ∈ P.patterns := by
  let _ := P.toStructure
  simp only [hdPairInDomFOM, FOMFormula.realize_or, FOMFormula.realize_and, FOMFormula.realize_eq,
    FOMFormula.realize_not, realize_hdSubPatFOM, realize_hdCtxPatFOM, pairPat]
  by_cases h : env v = env w <;> simp [h]

private noncomputable def hdPairCoversFOM {k : ℕ} {A : Type*} {α : Type} (v w x : α) :
    FOMFormula (hierDefLanguage k A) α :=
  FOMFormula.or
    (FOMFormula.and (FOMFormula.eq v w) (hdAncFOM v x))
    (FOMFormula.and (FOMFormula.not (FOMFormula.eq v w))
      (FOMFormula.and (hdAncFOM v x) (FOMFormula.not (hdAncFOM w x))))

private theorem realize_hdPairCoversFOM {k n : ℕ} {A : Type*} {T : KOrderedTree k A n}
    (P : HierarchicalDef T) {α : Type} (v w x : α) (env : α → Fin n) :
    (hdPairCoversFOM (k := k) (A := A) v w x).Realize (inst := P.toStructure) env ↔
      (pairPat (env v) (env w)).Covers T (env x) := by
  let _ := P.toStructure
  simp only [hdPairCoversFOM, FOMFormula.realize_or, FOMFormula.realize_and, FOMFormula.realize_eq,
    FOMFormula.realize_not, realize_hdAncFOM, pairPat]
  by_cases h : env v = env w
  · simp [h, Pattern.covers_subtree]
  · simp [h, Pattern.covers_context]

private noncomputable def hdPairSubpatFOM {k : ℕ} {A : Type*} {α : Type} (v₁ w₁ v₂ w₂ : α) :
    FOMFormula (hierDefLanguage k A) α :=
  FOMFormula.all (FOMFormula.imp
    (hdPairCoversFOM (some v₁) (some w₁) none)
    (hdPairCoversFOM (some v₂) (some w₂) none))

private theorem realize_hdPairSubpatFOM {k n : ℕ} {A : Type*} {T : KOrderedTree k A n}
    (P : HierarchicalDef T) {α : Type} (v₁ w₁ v₂ w₂ : α) (env : α → Fin n) :
    (hdPairSubpatFOM (k := k) (A := A) v₁ w₁ v₂ w₂).Realize (inst := P.toStructure) env ↔
      (pairPat (env v₁) (env w₁)).Subpat T (pairPat (env v₂) (env w₂)) := by
  let _ := P.toStructure
  simp only [hdPairSubpatFOM, FOMFormula.realize_all, FOMFormula.realize_imp,
    realize_hdPairCoversFOM, Option.elim_some, Option.elim_none, Pattern.subpat_iff]

private noncomputable def hdPairStrictSubpatFOM {k : ℕ} {A : Type*} {α : Type}
    (v₁ w₁ v₂ w₂ : α) : FOMFormula (hierDefLanguage k A) α :=
  FOMFormula.and
    (hdPairSubpatFOM v₁ w₁ v₂ w₂)
    (FOMFormula.not (FOMFormula.and (FOMFormula.eq v₁ v₂) (FOMFormula.eq w₁ w₂)))

private theorem realize_hdPairStrictSubpatFOM {k n : ℕ} {A : Type*} {T : KOrderedTree k A n}
    (P : HierarchicalDef T) {α : Type} (v₁ w₁ v₂ w₂ : α) (env : α → Fin n) :
    (hdPairStrictSubpatFOM (k := k) (A := A) v₁ w₁ v₂ w₂).Realize (inst := P.toStructure) env ↔
      (pairPat (env v₁) (env w₁)).StrictSubpat T (pairPat (env v₂) (env w₂)) := by
  let _ := P.toStructure
  simp only [hdPairStrictSubpatFOM, FOMFormula.realize_and, FOMFormula.realize_not,
    FOMFormula.realize_eq, realize_hdPairSubpatFOM, Pattern.strictSubpat_iff, ne_eq,
    pairPat_inj]

private noncomputable def hdPairDirectSubpatFOM {k : ℕ} {A : Type*} {α : Type}
    (v₁ w₁ v₂ w₂ : α) : FOMFormula (hierDefLanguage k A) α :=
  FOMFormula.and (hdPairInDomFOM v₁ w₁)
    (FOMFormula.and (hdPairInDomFOM v₂ w₂)
      (FOMFormula.and (hdPairStrictSubpatFOM v₁ w₁ v₂ w₂)
        (FOMFormula.not (FOMFormula.ex (FOMFormula.ex
          (FOMFormula.and (hdPairInDomFOM (some none) none)
            (FOMFormula.and
              (hdPairStrictSubpatFOM (some (some v₁)) (some (some w₁)) (some none) none)
              (hdPairStrictSubpatFOM (some none) none (some (some v₂)) (some (some w₂))))))))))

private theorem realize_hdPairDirectSubpatFOM {k n : ℕ} {A : Type*} {T : KOrderedTree k A n}
    (P : HierarchicalDef T) {α : Type} (v₁ w₁ v₂ w₂ : α) (env : α → Fin n) :
    (hdPairDirectSubpatFOM (k := k) (A := A) v₁ w₁ v₂ w₂).Realize (inst := P.toStructure) env ↔
      P.DirectSubpat (pairPat (env v₁) (env w₁)) (pairPat (env v₂) (env w₂)) := by
  let _ := P.toStructure
  simp only [hdPairDirectSubpatFOM, FOMFormula.realize_and, FOMFormula.realize_not,
    FOMFormula.realize_ex, realize_hdPairInDomFOM, realize_hdPairStrictSubpatFOM,
    Option.elim_some, Option.elim_none, HierarchicalDef.directSubpat_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩))
  · intro hno s hsP h1 h2
    exact hno ⟨s.toPair.1, s.toPair.2, by
      rw [pairPat_toPair (P.all_valid s hsP)]; exact ⟨hsP, h1, h2⟩⟩
  · rintro hall ⟨a, b, hP, h1, h2⟩
    exact hall (pairPat a b) hP h1 h2

private noncomputable def hdPairRootInBdFOM {k : ℕ} {A : Type*} {α : Type} (v w : α) :
    FOMFormula (hierDefLanguage k A) α :=
  FOMFormula.and (hdPairCoversFOM v w v)
    (FOMFormula.not (FOMFormula.ex (FOMFormula.ex
      (FOMFormula.and (hdPairDirectSubpatFOM (some none) none (some (some v)) (some (some w)))
        (hdPairCoversFOM (some none) none (some (some v)))))))

private theorem realize_hdPairRootInBdFOM {k n : ℕ} {A : Type*} {T : KOrderedTree k A n}
    (P : HierarchicalDef T) {α : Type} (v w : α) (env : α → Fin n)
    (_hp : pairPat (env v) (env w) ∈ P.patterns) :
    (hdPairRootInBdFOM (k := k) (A := A) v w).Realize (inst := P.toStructure) env ↔
      env v ∈ P.boundary (pairPat (env v) (env w)) := by
  let _ := P.toStructure
  simp only [hdPairRootInBdFOM, FOMFormula.realize_and, FOMFormula.realize_not,
    FOMFormula.realize_ex, realize_hdPairCoversFOM, realize_hdPairDirectSubpatFOM,
    Option.elim_some, Option.elim_none, P.mem_boundary]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · intro hno q hqp hqv
    exact hno ⟨q.toPair.1, q.toPair.2, by
      rw [pairPat_toPair (P.all_valid q hqp.1)]; exact ⟨hqp, hqv⟩⟩
  · rintro hall ⟨a, b, hqp, hqv⟩
    exact hall (pairPat a b) hqp hqv

private theorem mem_boundary_iff_eq_singleton {k n : ℕ} {A : Type*} {T : KOrderedTree k A n}
    (P : HierarchicalDef T) (hNF : P.IsNormalForm) {p : Pattern n} (hp : p ∈ P.patterns) :
    p.root ∈ P.boundary p ↔ P.boundary p = {p.root} := by
  rcases P.normalForm_cases hNF hp with ⟨v, rfl, hbd, _⟩ | ⟨v, w, _, rfl, hbd, _, _⟩ |
      ⟨v, _, rfl, hbd, _, _, _⟩ | ⟨v, _, w, rfl, hbd, _, _, _⟩
  · simp [Pattern.root_subtree, hbd]
  · simp [Pattern.root_context, hbd]
  · simp [Pattern.root_subtree, hbd]
  · simp [Pattern.root_context, hbd]

/-- 2-dimensional pure FO interpretation mapping a normal-form hierarchical definition `(T, P)` of a
ranked term tree `T` over `Σ` to its TSLP tree `P.tslpTree` in ancestor representation. -/
noncomputable def hierDefToTSLPTreeInterp (σ : RankedAlphabet) :
    FOMInterp (hierDefLanguage σ.maxRank σ.Sym)
      (treeAncLanguage (max 1 (tslpSignature σ).maxRank) (CircuitLabel (tslpSignature σ))) 2 where
  domain := hdPairInDomFOM 0 1
  rel {r} R := match r, R with
    | _, .anc => hdPairSubpatFOM (1, 0) (1, 1) (0, 0) (0, 1)
    | _, .label .copy => .bot
    | _, .label (.op (.termOp f)) =>
        FOMFormula.and (FOMFormula.eq (0, 0) (0, 1))
          (FOMFormula.and (hdPairRootInBdFOM (0, 0) (0, 1)) (hdLabelFOM f (0, 0)))
    | _, .label (.op (.ctxOp f idx)) =>
        FOMFormula.and (FOMFormula.not (FOMFormula.eq (0, 0) (0, 1)))
          (FOMFormula.and (hdPairRootInBdFOM (0, 0) (0, 1))
            (FOMFormula.and (hdLabelFOM f (0, 0))
              (hdEdgeFOM ⟨idx.val, lt_of_lt_of_le idx.isLt (σ.rank_le_maxRank f)⟩
                (0, 0) (0, 1))))
    | _, .label (.op .sub) =>
        FOMFormula.and (FOMFormula.eq (0, 0) (0, 1))
          (FOMFormula.not (hdPairRootInBdFOM (0, 0) (0, 1)))
    | _, .label (.op .comp) =>
        FOMFormula.and (FOMFormula.not (FOMFormula.eq (0, 0) (0, 1)))
          (FOMFormula.not (hdPairRootInBdFOM (0, 0) (0, 1)))
    | _, .edge i =>
        let case1Sub :=
          FOMFormula.and (FOMFormula.eq (0, 0) (0, 1))
            (FOMFormula.and (hdPairRootInBdFOM (0, 0) (0, 1))
              (FOMFormula.and (FOMFormula.eq (1, 0) (1, 1))
                (if hi : i.val < σ.maxRank then
                  hdEdgeFOM ⟨i.val, hi⟩ (0, 0) (1, 0)
                else .bot)))
        let case1Ctx :=
          FOMFormula.and (FOMFormula.not (FOMFormula.eq (0, 0) (0, 1)))
            (FOMFormula.and (hdPairRootInBdFOM (0, 0) (0, 1))
              (FOMFormula.and (FOMFormula.eq (1, 0) (1, 1))
                (FOMFormula.iOr fun f : σ.Sym => FOMFormula.iOr fun idx : Fin (σ.rank f) =>
                  FOMFormula.and (hdLabelFOM f (0, 0))
                    (FOMFormula.and
                      (hdEdgeFOM ⟨idx.val, lt_of_lt_of_le idx.isLt (σ.rank_le_maxRank f)⟩
                        (0, 0) (0, 1))
                      (if hi : i.val < σ.rank f - 1 then
                        let j := HierarchicalDef.skipIdx idx ⟨i.val, hi⟩
                        hdEdgeFOM ⟨j.val, lt_of_lt_of_le j.isLt (σ.rank_le_maxRank f)⟩
                          (0, 0) (1, 0)
                      else .bot)))))
        let case2Sub :=
          FOMFormula.and (FOMFormula.eq (0, 0) (0, 1))
            (FOMFormula.and (FOMFormula.not (hdPairRootInBdFOM (0, 0) (0, 1)))
              (FOMFormula.and (hdPairDirectSubpatFOM (1, 0) (1, 1) (0, 0) (0, 1))
                (if i.val = 0 then FOMFormula.not (FOMFormula.eq (1, 0) (1, 1))
                else if i.val = 1 then FOMFormula.eq (1, 0) (1, 1)
                else .bot)))
        let case2Ctx :=
          FOMFormula.and (FOMFormula.not (FOMFormula.eq (0, 0) (0, 1)))
            (FOMFormula.and (FOMFormula.not (hdPairRootInBdFOM (0, 0) (0, 1)))
              (FOMFormula.and (hdPairDirectSubpatFOM (1, 0) (1, 1) (0, 0) (0, 1))
                (if i.val = 0 then FOMFormula.eq (1, 0) (0, 0)
                else if i.val = 1 then FOMFormula.eq (1, 1) (0, 1)
                else .bot)))
        FOMFormula.or case1Sub (FOMFormula.or case1Ctx (FOMFormula.or case2Sub case2Ctx))

private theorem lexRank_pair_lt_iff {n : ℕ} (a b : Fin n × Fin n) :
    lexRank (fun j : Fin 2 => if j.val = 0 then a.1 else a.2) <
      lexRank (fun j : Fin 2 => if j.val = 0 then b.1 else b.2) ↔
    finProdFinEquiv a < finProdFinEquiv b := by
  have hlr : ∀ p : Fin n × Fin n,
      lexRank (fun j : Fin 2 => if j.val = 0 then p.1 else p.2) = (finProdFinEquiv p).val := by
    intro p
    rw [lexRank_apply, Fin.sum_univ_two]
    simp [finProdFinEquiv]; ring
  rw [hlr a, hlr b, Fin.lt_def]

theorem hierDefToTSLPTreeInterp_map {n : ℕ} {T : KOrderedTree σ.maxRank σ.Sym n}
    (P : HierarchicalDef T) (hT : IsRankedTermTree σ T) (hNF : P.IsNormalForm) :
    ∃ hpos : 0 < (hierDefToTSLPTreeInterp σ).card P.toOrderedStruct,
      (hierDefToTSLPTreeInterp σ).mapOfPos P.toOrderedStruct hpos =
        (P.tslpTree hT hNF).toAncOrderedStruct := by
  let _ : (hierDefLanguage σ.maxRank σ.Sym).Structure (Fin n) := P.toStructure
  obtain ⟨hc, hunr⟩ := FOMInterp.unrank_eq_of_strictMono
    (I := hierDefToTSLPTreeInterp σ) (M := P.toOrderedStruct)
    (fun a : Fin P.patCodes.card => fun j : Fin 2 =>
      ((if j.val = 0 then (P.patNode a).toPair.1 else (P.patNode a).toPair.2) :
        Fin P.toOrderedStruct.size))
    (fun a =>
      (realize_hdPairInDomFOM P 0 1 _).mpr (by
        change pairPat (P.patNode a).toPair.1 (P.patNode a).toPair.2 ∈ P.patterns
        rw [pairPat_toPair (P.all_valid _ (P.patNode_mem a))]
        exact P.patNode_mem a))
    (fun x hx => by
      have hx' := (realize_hdPairInDomFOM P 0 1 x).mp hx
      refine ⟨P.patIdx hx', funext fun j => ?_⟩
      rw [P.patNode_patIdx hx']
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero, pairPat]
      · split_ifs <;> rfl
      · split_ifs with h
        · exact h
        · rfl)
    (fun a b hab => by
      have h1 : lexRank (fun j : Fin 2 =>
            if j.val = 0 then (P.patNode a).toPair.1 else (P.patNode a).toPair.2) <
          lexRank (fun j : Fin 2 =>
            if j.val = 0 then (P.patNode b).toPair.1 else (P.patNode b).toPair.2) :=
        (lexRank_pair_lt_iff _ _).mpr (P.patNode_code_strictMono hab)
      exact h1)
  have hc' : (hierDefToTSLPTreeInterp σ).card P.toOrderedStruct = P.patCodes.card := hc
  refine ⟨hc'.symm ▸ P.patCodes_card_pos, OrderedStruct.ext hc' fun {r} R x => ?_⟩
  let x' : Fin r → Fin P.patCodes.card := fun p => Fin.cast hc' (x p)
  let env : Fin r × Fin 2 → Fin n :=
    fun p => (hierDefToTSLPTreeInterp σ).unrank P.toOrderedStruct (x p.1) p.2
  have hux0 : ∀ p : Fin r, env (p, 0) = (P.patNode (x' p)).toPair.1 := fun p =>
    congrFun (hunr (x p)) 0
  have hux1 : ∀ p : Fin r, env (p, 1) = (P.patNode (x' p)).toPair.2 := fun p =>
    congrFun (hunr (x p)) 1
  have hpair : ∀ p : Fin r, pairPat (env (p, 0)) (env (p, 1)) = P.patNode (x' p) := fun p => by
    rw [hux0 p, hux1 p, pairPat_toPair (P.all_valid _ (P.patNode_mem (x' p)))]
  have hroot_eq : ∀ p : Fin r, env (p, 0) = (P.patNode (x' p)).root := fun p => by
    rw [hux0 p]; cases P.patNode (x' p) <;> rfl
  have hbd_iff : ∀ p : Fin r,
      @FOMFormula.Realize (hierDefLanguage σ.maxRank σ.Sym) _ n P.toStructure
        (hdPairRootInBdFOM (p, 0) (p, 1)) env ↔
      P.boundary (P.patNode (x' p)) = {(P.patNode (x' p)).root} := fun p => by
    have h1 := realize_hdPairRootInBdFOM P (p, 0) (p, 1) env
      (by rw [hpair p]; exact P.patNode_mem (x' p))
    rw [hpair p, hroot_eq p] at h1
    exact h1.trans (mem_boundary_iff_eq_singleton P hNF (P.patNode_mem (x' p)))
  have hsub_iff : ∀ p : Fin r,
      env (p, 0) = env (p, 1) ↔ ¬ (P.patNode (x' p)).isContext := fun p => by
    rw [hux0 p, hux1 p]
    have hv := P.all_valid _ (P.patNode_mem (x' p))
    cases hp : P.patNode (x' p) with
    | subtree v => simp [Pattern.toPair_subtree, Pattern.isContext_subtree]
    | context v w =>
        rw [hp] at hv
        have hne : v ≠ w := fun h => T.properAnc_irrefl v (h ▸ hv)
        simp [Pattern.toPair_context, Pattern.isContext_context, hne]
  cases R with
  | anc =>
      have hlhs : @RelMap (treeAncLanguage _ _) _
          ((hierDefToTSLPTreeInterp σ).targetStructure P.toOrderedStruct) 2 TreeAncRel.anc x ↔
          (hdPairSubpatFOM (1, 0) (1, 1) (0, 0) (0, 1)).Realize env := Iff.rfl
      have hrhs : @RelMap (treeAncLanguage _ _) _
          (P.tslpTree hT hNF).toAncStructure 2 TreeAncRel.anc (Fin.cast hc' ∘ x) ↔
          (P.tslpTree hT hNF).Anc (x' 0) (x' 1) := Iff.rfl
      refine hlhs.trans (Iff.trans ?_ hrhs.symm)
      refine (realize_hdPairSubpatFOM P (1, 0) (1, 1) (0, 0) (0, 1) env).trans ?_
      rw [hpair 0, hpair 1, P.tslpTree_anc_iff hT hNF]
  | label l =>
      have hlhs : @RelMap (treeAncLanguage _ _) _
          ((hierDefToTSLPTreeInterp σ).targetStructure P.toOrderedStruct) 1
          (TreeAncRel.label l) x ↔
          ((hierDefToTSLPTreeInterp σ).rel (TreeAncRel.label l)).Realize env := Iff.rfl
      have hrhs : @RelMap (treeAncLanguage _ _) _
          (P.tslpTree hT hNF).toAncStructure 1 (TreeAncRel.label l) (Fin.cast hc' ∘ x) ↔
          (P.tslpTree hT hNF).label (x' 0) l := Iff.rfl
      refine hlhs.trans (Iff.trans ?_ hrhs.symm)
      rw [P.tslpTree_label_iff hT hNF]
      cases l with
      | copy =>
          change @FOMFormula.Realize (hierDefLanguage σ.maxRank σ.Sym) _ n P.toStructure
            FOMFormula.bot env ↔ _
          simp
      | op op =>
          cases op with
          | termOp f =>
              change @FOMFormula.Realize (hierDefLanguage σ.maxRank σ.Sym) _ n P.toStructure
                (FOMFormula.and (FOMFormula.eq (0, 0) (0, 1))
                  (FOMFormula.and (hdPairRootInBdFOM (0, 0) (0, 1)) (hdLabelFOM f (0, 0)))) env ↔
                CircuitLabel.op (σ := tslpSignature σ) (TslpOp.termOp f) =
                  CircuitLabel.op (σ := tslpSignature σ)
                    (P.tslpOpOf hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)))
              refine Iff.trans ?_ (iff_of_eq (CircuitLabel.op.injEq _ _)).symm
              simp only [FOMFormula.realize_and, FOMFormula.realize_eq, realize_hdLabelFOM,
                hbd_iff 0]
              rcases P.normalForm_cases hNF (P.patNode_mem (x' 0)) with
                  ⟨v, hv, hbd, _⟩ | ⟨v, w, i₀, hv, hbd, hsw, _⟩ |
                  ⟨v, u, hv, hbd, _, _, _⟩ | ⟨v, u, w, hv, hbd, _, _, _⟩
              · have h0 : env (0, 0) = v := by rw [hux0 0, hv]; rfl
                have h1 : env (0, 1) = v := by rw [hux1 0, hv]; rfl
                have hop : P.tslpOpOf hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)) =
                    .termOp (T.rankedOp hT v) := by
                  have hcast : ∀ p (hp : p ∈ P.patterns), p = .subtree v →
                      P.tslpOpOf hT hNF p hp = .termOp (T.rankedOp hT v) := by
                    rintro _ hp rfl; exact P.tslpOpOf_type1_sub hT hNF hp (hv ▸ hbd)
                  exact hcast _ _ hv
                rw [h0, h1, hbd, hop, hv]
                simp only [Pattern.root_subtree, true_and]
                exact ⟨fun h => congrArg TslpOp.termOp (T.rankedOp_eq_of_label hT h).symm,
                  fun h => by injection h with h'; exact h' ▸ T.rankedOp_label hT v⟩
              · have hne : env (0, 0) ≠ env (0, 1) := by
                  intro h; rw [hsub_iff 0, hv] at h; exact h rfl
                have hilt : i₀.val < σ.rank (T.rankedOp hT v) :=
                  (hT.2 v _ (T.rankedOp_label hT v) i₀).mp (Option.isSome_iff_exists.mpr ⟨w, hsw⟩)
                have hop : P.tslpOpOf hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)) =
                    .ctxOp (T.rankedOp hT v) ⟨i₀.val, hilt⟩ := by
                  have hcast : ∀ p (hp : p ∈ P.patterns), p = .context v w →
                      P.tslpOpOf hT hNF p hp = .ctxOp (T.rankedOp hT v) ⟨i₀.val, hilt⟩ := by
                    rintro _ hp rfl
                    exact P.tslpOpOf_type1_ctx hT hNF hp (hv ▸ hbd) (idx := ⟨i₀.val, hilt⟩) hsw
                  exact hcast _ _ hv
                rw [hop]; simp [hne]
              · have hop : P.tslpOpOf hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)) = .sub := by
                  have hcast : ∀ p (hp : p ∈ P.patterns), p = .subtree v →
                      P.tslpOpOf hT hNF p hp = .sub := by
                    rintro _ hp rfl; exact P.tslpOpOf_type2_sub hT hNF hp (hv ▸ hbd)
                  exact hcast _ _ hv
                rw [hbd, hop]; simp [Finset.empty_ne_singleton]
              · have hop : P.tslpOpOf hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)) = .comp := by
                  have hcast : ∀ p (hp : p ∈ P.patterns), p = .context v w →
                      P.tslpOpOf hT hNF p hp = .comp := by
                    rintro _ hp rfl; exact P.tslpOpOf_type2_ctx hT hNF hp (hv ▸ hbd)
                  exact hcast _ _ hv
                rw [hbd, hop]; simp [Finset.empty_ne_singleton]
          | ctxOp f idx =>
              change @FOMFormula.Realize (hierDefLanguage σ.maxRank σ.Sym) _ n P.toStructure
                (FOMFormula.and (FOMFormula.not (FOMFormula.eq (0, 0) (0, 1)))
                  (FOMFormula.and (hdPairRootInBdFOM (0, 0) (0, 1))
                    (FOMFormula.and (hdLabelFOM f (0, 0))
                      (hdEdgeFOM ⟨idx.val, lt_of_lt_of_le idx.isLt (σ.rank_le_maxRank f)⟩
                        (0, 0) (0, 1))))) env ↔
                CircuitLabel.op (σ := tslpSignature σ) (TslpOp.ctxOp f idx) =
                  CircuitLabel.op (σ := tslpSignature σ)
                    (P.tslpOpOf hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)))
              refine Iff.trans ?_ (iff_of_eq (CircuitLabel.op.injEq _ _)).symm
              simp only [FOMFormula.realize_and, FOMFormula.realize_not, FOMFormula.realize_eq,
                realize_hdLabelFOM, realize_hdEdgeFOM, hbd_iff 0]
              rcases P.normalForm_cases hNF (P.patNode_mem (x' 0)) with
                  ⟨v, hv, hbd, _⟩ | ⟨v, w, i₀, hv, hbd, hsw, _⟩ |
                  ⟨v, u, hv, hbd, _, _, _⟩ | ⟨v, u, w, hv, hbd, _, _, _⟩
              · have heq : env (0, 0) = env (0, 1) := by
                  rw [hsub_iff 0, hv]; simp [Pattern.isContext_subtree]
                have hop : P.tslpOpOf hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)) =
                    .termOp (T.rankedOp hT v) := by
                  have hcast : ∀ p (hp : p ∈ P.patterns), p = .subtree v →
                      P.tslpOpOf hT hNF p hp = .termOp (T.rankedOp hT v) := by
                    rintro _ hp rfl; exact P.tslpOpOf_type1_sub hT hNF hp (hv ▸ hbd)
                  exact hcast _ _ hv
                rw [hop]; simp [heq]
              · have h0 : env (0, 0) = v := by rw [hux0 0, hv]; rfl
                have h1 : env (0, 1) = w := by rw [hux1 0, hv]; rfl
                have hne : v ≠ w := by
                  have hv' := P.all_valid _ (P.patNode_mem (x' 0)); rw [hv] at hv'
                  exact fun h => T.properAnc_irrefl v (h ▸ hv')
                have hilt : i₀.val < σ.rank (T.rankedOp hT v) :=
                  (hT.2 v _ (T.rankedOp_label hT v) i₀).mp (Option.isSome_iff_exists.mpr ⟨w, hsw⟩)
                have hop : P.tslpOpOf hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)) =
                    .ctxOp (T.rankedOp hT v) ⟨i₀.val, hilt⟩ := by
                  have hcast : ∀ p (hp : p ∈ P.patterns), p = .context v w →
                      P.tslpOpOf hT hNF p hp = .ctxOp (T.rankedOp hT v) ⟨i₀.val, hilt⟩ := by
                    rintro _ hp rfl
                    exact P.tslpOpOf_type1_ctx hT hNF hp (hv ▸ hbd) (idx := ⟨i₀.val, hilt⟩) hsw
                  exact hcast _ _ hv
                rw [h0, h1, hbd, hop, hv]
                simp only [Pattern.root_context, hne, not_false_eq_true, true_and]
                constructor
                · rintro ⟨hlab, hedge⟩
                  have hfeq : f = T.rankedOp hT v := (T.rankedOp_eq_of_label hT hlab).symm
                  have hval : idx.val = i₀.val :=
                    congrArg Fin.val (T.edge_disjoint v _ i₀ w hedge hsw)
                  have hgen : ∀ (f₁ f₂ : σ.Sym) (_hf : f₁ = f₂) (a : Fin (σ.rank f₁))
                      (b : Fin (σ.rank f₂)), a.val = b.val → TslpOp.ctxOp f₁ a = .ctxOp f₂ b := by
                    rintro _ _ rfl _ _ h; congr 1; exact Fin.ext h
                  exact hgen _ _ hfeq _ _ hval
                · intro heq
                  cases heq
                  exact ⟨T.rankedOp_label hT v, hsw⟩
              · have hop : P.tslpOpOf hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)) = .sub := by
                  have hcast : ∀ p (hp : p ∈ P.patterns), p = .subtree v →
                      P.tslpOpOf hT hNF p hp = .sub := by
                    rintro _ hp rfl; exact P.tslpOpOf_type2_sub hT hNF hp (hv ▸ hbd)
                  exact hcast _ _ hv
                rw [hbd, hop]; simp [Finset.empty_ne_singleton]
              · have hop : P.tslpOpOf hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)) = .comp := by
                  have hcast : ∀ p (hp : p ∈ P.patterns), p = .context v w →
                      P.tslpOpOf hT hNF p hp = .comp := by
                    rintro _ hp rfl; exact P.tslpOpOf_type2_ctx hT hNF hp (hv ▸ hbd)
                  exact hcast _ _ hv
                rw [hbd, hop]; simp [Finset.empty_ne_singleton]
          | sub =>
              change @FOMFormula.Realize (hierDefLanguage σ.maxRank σ.Sym) _ n P.toStructure
                (FOMFormula.and (FOMFormula.eq (0, 0) (0, 1))
                  (FOMFormula.not (hdPairRootInBdFOM (0, 0) (0, 1)))) env ↔
                CircuitLabel.op (σ := tslpSignature σ) TslpOp.sub =
                  CircuitLabel.op (σ := tslpSignature σ)
                    (P.tslpOpOf hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)))
              refine Iff.trans ?_ (iff_of_eq (CircuitLabel.op.injEq _ _)).symm
              simp only [FOMFormula.realize_and, FOMFormula.realize_not, FOMFormula.realize_eq,
                hbd_iff 0, hsub_iff 0]
              rcases P.normalForm_cases hNF (P.patNode_mem (x' 0)) with
                  ⟨v, hv, hbd, _⟩ | ⟨v, w, i₀, hv, hbd, hsw, _⟩ |
                  ⟨v, u, hv, hbd, _, _, _⟩ | ⟨v, u, w, hv, hbd, _, _, _⟩
              · have hop : P.tslpOpOf hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)) =
                    .termOp (T.rankedOp hT v) := by
                  have hcast : ∀ p (hp : p ∈ P.patterns), p = .subtree v →
                      P.tslpOpOf hT hNF p hp = .termOp (T.rankedOp hT v) := by
                    rintro _ hp rfl; exact P.tslpOpOf_type1_sub hT hNF hp (hv ▸ hbd)
                  exact hcast _ _ hv
                rw [hbd, hop, hv]; simp [Pattern.root_subtree]
              · have hilt : i₀.val < σ.rank (T.rankedOp hT v) :=
                  (hT.2 v _ (T.rankedOp_label hT v) i₀).mp (Option.isSome_iff_exists.mpr ⟨w, hsw⟩)
                have hop : P.tslpOpOf hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)) =
                    .ctxOp (T.rankedOp hT v) ⟨i₀.val, hilt⟩ := by
                  have hcast : ∀ p (hp : p ∈ P.patterns), p = .context v w →
                      P.tslpOpOf hT hNF p hp = .ctxOp (T.rankedOp hT v) ⟨i₀.val, hilt⟩ := by
                    rintro _ hp rfl
                    exact P.tslpOpOf_type1_ctx hT hNF hp (hv ▸ hbd) (idx := ⟨i₀.val, hilt⟩) hsw
                  exact hcast _ _ hv
                rw [hbd, hop, hv]; simp [Pattern.root_context]
              · have hop : P.tslpOpOf hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)) = .sub := by
                  have hcast : ∀ p (hp : p ∈ P.patterns), p = .subtree v →
                      P.tslpOpOf hT hNF p hp = .sub := by
                    rintro _ hp rfl; exact P.tslpOpOf_type2_sub hT hNF hp (hv ▸ hbd)
                  exact hcast _ _ hv
                rw [hbd, hop, hv]; simp [Pattern.isContext_subtree, Finset.empty_ne_singleton]; rfl
              · have hop : P.tslpOpOf hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)) = .comp := by
                  have hcast : ∀ p (hp : p ∈ P.patterns), p = .context v w →
                      P.tslpOpOf hT hNF p hp = .comp := by
                    rintro _ hp rfl; exact P.tslpOpOf_type2_ctx hT hNF hp (hv ▸ hbd)
                  exact hcast _ _ hv
                rw [hbd, hop, hv]; simp [Pattern.isContext_context]
          | comp =>
              change @FOMFormula.Realize (hierDefLanguage σ.maxRank σ.Sym) _ n P.toStructure
                (FOMFormula.and (FOMFormula.not (FOMFormula.eq (0, 0) (0, 1)))
                  (FOMFormula.not (hdPairRootInBdFOM (0, 0) (0, 1)))) env ↔
                CircuitLabel.op (σ := tslpSignature σ) TslpOp.comp =
                  CircuitLabel.op (σ := tslpSignature σ)
                    (P.tslpOpOf hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)))
              refine Iff.trans ?_ (iff_of_eq (CircuitLabel.op.injEq _ _)).symm
              simp only [FOMFormula.realize_and, FOMFormula.realize_not, FOMFormula.realize_eq,
                hbd_iff 0, hsub_iff 0]
              rcases P.normalForm_cases hNF (P.patNode_mem (x' 0)) with
                  ⟨v, hv, hbd, _⟩ | ⟨v, w, i₀, hv, hbd, hsw, _⟩ |
                  ⟨v, u, hv, hbd, _, _, _⟩ | ⟨v, u, w, hv, hbd, _, _, _⟩
              · have hop : P.tslpOpOf hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)) =
                    .termOp (T.rankedOp hT v) := by
                  have hcast : ∀ p (hp : p ∈ P.patterns), p = .subtree v →
                      P.tslpOpOf hT hNF p hp = .termOp (T.rankedOp hT v) := by
                    rintro _ hp rfl; exact P.tslpOpOf_type1_sub hT hNF hp (hv ▸ hbd)
                  exact hcast _ _ hv
                rw [hbd, hop, hv]; simp [Pattern.root_subtree]
              · have hilt : i₀.val < σ.rank (T.rankedOp hT v) :=
                  (hT.2 v _ (T.rankedOp_label hT v) i₀).mp (Option.isSome_iff_exists.mpr ⟨w, hsw⟩)
                have hop : P.tslpOpOf hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)) =
                    .ctxOp (T.rankedOp hT v) ⟨i₀.val, hilt⟩ := by
                  have hcast : ∀ p (hp : p ∈ P.patterns), p = .context v w →
                      P.tslpOpOf hT hNF p hp = .ctxOp (T.rankedOp hT v) ⟨i₀.val, hilt⟩ := by
                    rintro _ hp rfl
                    exact P.tslpOpOf_type1_ctx hT hNF hp (hv ▸ hbd) (idx := ⟨i₀.val, hilt⟩) hsw
                  exact hcast _ _ hv
                rw [hbd, hop, hv]; simp [Pattern.root_context]
              · have hop : P.tslpOpOf hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)) = .sub := by
                  have hcast : ∀ p (hp : p ∈ P.patterns), p = .subtree v →
                      P.tslpOpOf hT hNF p hp = .sub := by
                    rintro _ hp rfl; exact P.tslpOpOf_type2_sub hT hNF hp (hv ▸ hbd)
                  exact hcast _ _ hv
                rw [hbd, hop, hv]; simp [Pattern.isContext_subtree]
              · have hop : P.tslpOpOf hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)) = .comp := by
                  have hcast : ∀ p (hp : p ∈ P.patterns), p = .context v w →
                      P.tslpOpOf hT hNF p hp = .comp := by
                    rintro _ hp rfl; exact P.tslpOpOf_type2_ctx hT hNF hp (hv ▸ hbd)
                  exact hcast _ _ hv
                rw [hbd, hop, hv]; simp [Pattern.isContext_context, Finset.empty_ne_singleton]; rfl
  | edge i =>
      have hlhs : @RelMap (treeAncLanguage _ _) _
          ((hierDefToTSLPTreeInterp σ).targetStructure P.toOrderedStruct) 2
          (TreeAncRel.edge i) x ↔
          ((hierDefToTSLPTreeInterp σ).rel (TreeAncRel.edge i)).Realize env := Iff.rfl
      have hrhs : @RelMap (treeAncLanguage _ _) _
          (P.tslpTree hT hNF).toAncStructure 2 (TreeAncRel.edge i) (Fin.cast hc' ∘ x) ↔
          (P.tslpTree hT hNF).succ (x' 0) i = some (x' 1) := Iff.rfl
      refine hlhs.trans (Iff.trans ?_ hrhs.symm)
      rw [P.tslpTree_succ_iff hT hNF]
      simp only [hierDefToTSLPTreeInterp, FOMFormula.realize_or, FOMFormula.realize_and,
        FOMFormula.realize_not, FOMFormula.realize_eq, FOMFormula.realize_iOr,
        realize_hdPairDirectSubpatFOM P, hpair 0, hpair 1, hbd_iff 0]
      rcases P.normalForm_cases hNF (P.patNode_mem (x' 0)) with
          ⟨v, hv, hbd, _⟩ | ⟨v, w, i₀, hv, hbd, hsw, _⟩ |
          ⟨v, u, hv, hbd, _, _, hdir⟩ | ⟨v, u, w, hv, hbd, h1, h2, hdir⟩
      · -- Type 1 `.subtree v`
        have h0 : env (0, 0) = v := by rw [hux0 0, hv]; rfl
        have h1' : env (0, 1) = v := by rw [hux1 0, hv]; rfl
        have hchild : P.tslpChildPat hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)) i =
            if hi : i.val < σ.rank (T.rankedOp hT v) then
              some (.subtree (T.rankedChild hT v ⟨i.val, hi⟩))
            else none := by
          have hcast : ∀ p (hp : p ∈ P.patterns), p = .subtree v →
              P.tslpChildPat hT hNF p hp i =
                if hi : i.val < σ.rank (T.rankedOp hT v) then
                  some (.subtree (T.rankedChild hT v ⟨i.val, hi⟩))
                else none := by
            rintro _ hp rfl; exact P.tslpChildPat_type1_sub hT hNF hp (hv ▸ hbd) i
          exact hcast _ _ hv
        rw [h0, h1', hbd, hchild, hv]
        simp only [Pattern.root_subtree, not_true_eq_false, false_and, true_and, or_false]
        by_cases hi : i.val < σ.maxRank
        · simp only [hi, ↓reduceDIte, realize_hdEdgeFOM, h0]
          constructor
          · rintro ⟨heq1, hedge⟩
            have hp1 : P.patNode (x' 1) = .subtree (env (1, 0)) := by
              rw [← hpair 1]; simp [pairPat, heq1]
            have hlt : i.val < σ.rank (T.rankedOp hT v) :=
              (hT.2 v _ (T.rankedOp_label hT v) ⟨i.val, hi⟩).mp
                (Option.isSome_iff_exists.mpr ⟨_, hedge⟩)
            simp only [hlt, ↓reduceDIte, hp1, Option.some.injEq, Pattern.subtree.injEq]
            exact Option.some.inj ((T.rankedChild_spec hT v ⟨i.val, hlt⟩).symm.trans hedge)
          · intro h
            split_ifs at h with hlt
            injection h with hp1
            have h10 : env (1, 0) = T.rankedChild hT v ⟨i.val, hlt⟩ := by
              rw [hux0 1, ← hp1]; rfl
            have h11 : env (1, 1) = T.rankedChild hT v ⟨i.val, hlt⟩ := by
              rw [hux1 1, ← hp1]; rfl
            exact ⟨h10.trans h11.symm, h10.symm ▸ T.rankedChild_spec hT v ⟨i.val, hlt⟩⟩
        · have hlt : ¬ i.val < σ.rank (T.rankedOp hT v) :=
            fun h => hi (lt_of_lt_of_le h (σ.rank_le_maxRank _))
          simp [hi, hlt]
      · -- Type 1 `.context v w`
        have h0 : env (0, 0) = v := by rw [hux0 0, hv]; rfl
        have h1' : env (0, 1) = w := by rw [hux1 0, hv]; rfl
        have hne : v ≠ w := by
          have hv' := P.all_valid _ (P.patNode_mem (x' 0)); rw [hv] at hv'
          exact fun h => T.properAnc_irrefl v (h ▸ hv')
        have hilt0 : i₀.val < σ.rank (T.rankedOp hT v) :=
          (hT.2 v _ (T.rankedOp_label hT v) i₀).mp (Option.isSome_iff_exists.mpr ⟨w, hsw⟩)
        let idx : Fin (σ.rank (T.rankedOp hT v)) := ⟨i₀.val, hilt0⟩
        have hchild : P.tslpChildPat hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)) i =
            if hi : i.val < σ.rank (T.rankedOp hT v) - 1 then
              some (.subtree (T.rankedChild hT v (HierarchicalDef.skipIdx idx ⟨i.val, hi⟩)))
            else none := by
          have hcast : ∀ p (hp : p ∈ P.patterns), p = .context v w →
              P.tslpChildPat hT hNF p hp i =
                if hi : i.val < σ.rank (T.rankedOp hT v) - 1 then
                  some (.subtree (T.rankedChild hT v (HierarchicalDef.skipIdx idx ⟨i.val, hi⟩)))
                else none := by
            rintro _ hp rfl
            exact P.tslpChildPat_type1_ctx hT hNF hp (hv ▸ hbd) (idx := idx) hsw i
          exact hcast _ _ hv
        rw [h0, h1', hbd, hchild, hv]
        simp only [Pattern.root_context, hne, false_and, not_false_eq_true, true_and, false_or,
          not_true_eq_false, or_false, realize_hdLabelFOM, realize_hdEdgeFOM, h0, h1']
        constructor
        · rintro ⟨heq1, f, idx', hlabf, hsw', hstep⟩
          have hfeq : f = T.rankedOp hT v := (T.rankedOp_eq_of_label hT hlabf).symm
          subst hfeq
          have hidxeq : idx' = idx := Fin.ext (congrArg (Fin.val : Fin σ.maxRank → ℕ)
            (T.edge_disjoint v _ i₀ w hsw' hsw))
          subst hidxeq
          by_cases hi : i.val < σ.rank (T.rankedOp hT v) - 1
          · simp only [hi, ↓reduceDIte, realize_hdEdgeFOM, h0] at hstep ⊢
            have hp1 : P.patNode (x' 1) = .subtree (env (1, 0)) := by
              rw [← hpair 1]; simp [pairPat, heq1]
            rw [hp1]; congr 2
            exact Option.some.inj
              ((T.rankedChild_spec hT v (HierarchicalDef.skipIdx idx ⟨i.val, hi⟩)).symm.trans
                hstep)
          · simp [hi] at hstep
        · intro h
          split_ifs at h with hi
          injection h with hp1
          have h10 : env (1, 0) = T.rankedChild hT v (HierarchicalDef.skipIdx idx ⟨i.val, hi⟩) := by
            rw [hux0 1, ← hp1]; rfl
          have h11 : env (1, 1) = T.rankedChild hT v (HierarchicalDef.skipIdx idx ⟨i.val, hi⟩) := by
            rw [hux1 1, ← hp1]; rfl
          refine ⟨h10.trans h11.symm, T.rankedOp hT v, idx, T.rankedOp_label hT v, hsw, ?_⟩
          simp only [hi, ↓reduceDIte, realize_hdEdgeFOM, h0, h10]
          exact T.rankedChild_spec hT v (HierarchicalDef.skipIdx idx ⟨i.val, hi⟩)
      · -- Type 2 `.subtree v`
        have h0 : env (0, 0) = v := by rw [hux0 0, hv]; rfl
        have h1' : env (0, 1) = v := by rw [hux1 0, hv]; rfl
        have hdir' : P.directSubpats (.subtree v) = {.context v u, .subtree u} := hv ▸ hdir
        have hchild : P.tslpChildPat hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)) i =
            if i.val = 0 then some (.context v u)
            else if i.val = 1 then some (.subtree u) else none := by
          have hcast : ∀ p (hp : p ∈ P.patterns), p = .subtree v →
              P.tslpChildPat hT hNF p hp i =
                if i.val = 0 then some (.context v u)
                else if i.val = 1 then some (.subtree u) else none := by
            rintro _ hp rfl; exact P.tslpChildPat_type2_sub hT hNF hp (hv ▸ hbd) hdir' i
          exact hcast _ _ hv
        rw [h0, h1', hbd, hchild, hv]
        simp only [Pattern.root_subtree, Finset.empty_ne_singleton, false_and, not_false_eq_true,
              true_and,
          false_or, or_false, not_true_eq_false]
        rw [← P.mem_directSubpats, hdir', Finset.mem_insert, Finset.mem_singleton]
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte, FOMFormula.realize_not, FOMFormula.realize_eq, hsub_iff 1,
            not_not, Option.some.injEq]
          constructor
          · rintro ⟨hmem | hmem, hctx⟩
            · exact hmem.symm
            · rw [hmem] at hctx; simp [Pattern.isContext_subtree] at hctx
          · intro heq; rw [← heq]; exact ⟨Or.inl rfl, rfl⟩
        · by_cases hi1 : i.val = 1
          · simp only [hi0, ↓reduceIte]
            simp only [hi1, ↓reduceIte, FOMFormula.realize_eq, hsub_iff 1, Option.some.injEq]
            constructor
            · rintro ⟨hmem | hmem, hsub⟩
              · rw [hmem] at hsub; simp [Pattern.isContext_context] at hsub
              · exact hmem.symm
            · intro heq; rw [← heq]; exact ⟨Or.inr rfl, by simp [Pattern.isContext_subtree]⟩
          · simp [hi0, hi1]
      · -- Type 2 `.context v w`
        have h0 : env (0, 0) = v := by rw [hux0 0, hv]; rfl
        have h1' : env (0, 1) = w := by rw [hux1 0, hv]; rfl
        have hne : v ≠ w := by
          have hv' := P.all_valid _ (P.patNode_mem (x' 0)); rw [hv] at hv'
          exact fun h => T.properAnc_irrefl v (h ▸ hv')
        have hdir' : P.directSubpats (.context v w) = {.context v u, .context u w} := hv ▸ hdir
        have hne_vu : u ≠ v := fun h => T.properAnc_irrefl v (h ▸ P.all_valid _ h1.1)
        have hne_uw : u ≠ w := fun h => T.properAnc_irrefl w (h ▸ P.all_valid _ h2.1)
        have hchild : P.tslpChildPat hT hNF (P.patNode (x' 0)) (P.patNode_mem (x' 0)) i =
            if i.val = 0 then some (.context v u)
            else if i.val = 1 then some (.context u w) else none := by
          have hcast : ∀ p (hp : p ∈ P.patterns), p = .context v w →
              P.tslpChildPat hT hNF p hp i =
                if i.val = 0 then some (.context v u)
                else if i.val = 1 then some (.context u w) else none := by
            rintro _ hp rfl; exact P.tslpChildPat_type2_ctx hT hNF hp (hv ▸ hbd) hdir' i
          exact hcast _ _ hv
        rw [h0, h1', hbd, hchild, hv]
        simp only [Pattern.root_context, hne, Finset.empty_ne_singleton, false_and,
              not_false_eq_true,
          true_and, false_or]
        rw [← P.mem_directSubpats, hdir', Finset.mem_insert, Finset.mem_singleton]
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte, FOMFormula.realize_eq, hux0 1, h0, Option.some.injEq]
          constructor
          · rintro ⟨hmem | hmem, hfst⟩
            · exact hmem.symm
            · rw [hmem] at hfst; exact absurd hfst hne_vu
          · intro heq; rw [← heq]; exact ⟨Or.inl rfl, rfl⟩
        · by_cases hi1 : i.val = 1
          · simp only [hi0, ↓reduceIte]
            simp only [hi1, ↓reduceIte, FOMFormula.realize_eq, hux1 1, h1', Option.some.injEq]
            constructor
            · rintro ⟨hmem | hmem, hsnd⟩
              · rw [hmem] at hsnd; exact absurd hsnd hne_uw
              · exact hmem.symm
            · intro heq; rw [← heq]; exact ⟨Or.inr rfl, rfl⟩
          · simp [hi0, hi1]

end HierDefToTSLPTree

/-! ### Canonical balanced TSLP, TSLP tree, and balanced term for `t : Term σ` -/

section BalancedTSLP

variable {σ : RankedAlphabet}

private theorem arbNormalFormHierDef_isNormalForm {k n : ℕ} {A : Type*} [Fintype A]
    (T : KOrderedTree k A n) : T.arbNormalFormHierDef.IsNormalForm := by
  obtain ⟨_, _, _, hB⟩ := normalFormHierDef_fomComputable k A
  exact (hB T).1

/-- The uncompacted TSLP tree over `𝒜(Σ)` built from the canonical normal-form hierarchical
definition of `t.toTree`. -/
noncomputable def Term.balancedTSLPTree (t : Term σ) :
    KOrderedTree (max 1 (tslpSignature σ).maxRank) (CircuitLabel (tslpSignature σ))
      t.toTree.arbNormalFormHierDef.patCodes.card :=
  t.toTree.arbNormalFormHierDef.tslpTree t.toTree_isRankedTermTree
    (arbNormalFormHierDef_isNormalForm t.toTree)

/-- Canonical normal-form TSLP (`NormalFormTSLP σ`) for a term `t : Term σ`, obtained as the minimal
DAG of `t.balancedTSLPTree`. -/
noncomputable def Term.balancedTSLP (t : Term σ) : NormalFormTSLP σ :=
  t.toTree.arbNormalFormHierDef.tslpOfNormalForm t.toTree_isRankedTermTree
    (arbNormalFormHierDef_isNormalForm t.toTree)

/-- Canonical balanced term over `ℱ(𝒜)` obtained by unfolding `t.balancedTSLP`. -/
noncomputable def Term.balancedTerm (t : Term σ) : SortedTerm (tslpSignature σ) .term :=
  t.balancedTSLP.out_sort ▸
    t.balancedTSLP.circuit.toSortedTermGate t.balancedTSLP.copyFree t.balancedTSLP.circuit.out

theorem Term.balancedTSLP_toECOrderedStruct (t : Term σ) :
    t.balancedTSLP.circuit.toECOrderedStruct =
      t.balancedTSLPTree.minDagPointed.toECOrderedStruct :=
  t.toTree.arbNormalFormHierDef.tslpOfNormalForm_toECOrderedStruct t.toTree_isRankedTermTree
    (arbNormalFormHierDef_isNormalForm t.toTree)

theorem Term.balancedTSLP_evalTerm (t : Term σ) [Nonempty (Term σ)] :
    t.balancedTSLP.evalTerm = t := by
  unfold Term.balancedTSLP
  rw [HierarchicalDef.tslpOfNormalForm_evalTerm]
  exact t.subtermAt_toTree_root

theorem Term.balancedTSLP_eval_linearFuncAlgebra (𝒜 : Algebra σ) (t : Term σ) :
    (SortedCircuit.castSort (linearFuncAlgebra 𝒜) t.balancedTSLP.out_sort
      (t.balancedTSLP.circuit.eval (linearFuncAlgebra 𝒜)) : 𝒜.Carrier) = t.eval 𝒜 := by
  have : Nonempty (Term σ) := ⟨t⟩
  rw [t.balancedTSLP.eval_linearFuncAlgebra 𝒜, t.balancedTSLP_evalTerm]

theorem Term.balancedTerm_eval (𝒜 : Algebra σ) (t : Term σ) :
    t.balancedTerm.eval (linearFuncAlgebra 𝒜) = t.eval 𝒜 := by
  have hcast : ∀ {s₁ s₂ : TslpSort} (h : s₁ = s₂) (u : SortedTerm (tslpSignature σ) s₁),
      (h ▸ u).eval (linearFuncAlgebra 𝒜) =
        SortedCircuit.castSort (linearFuncAlgebra 𝒜) h (u.eval (linearFuncAlgebra 𝒜)) := by
    rintro _ _ rfl _; rfl
  unfold Term.balancedTerm
  rw [hcast, SortedCircuit.eval_toSortedTermGate, ← SortedCircuit.eval_eq_evalGate]
  exact t.balancedTSLP_eval_linearFuncAlgebra 𝒜

/-- Unfolding a copy-free circuit `C` into a `SortedTerm` does not exceed the circuit's depth. -/
theorem SortedCircuit.depth_toSortedTermGate_le {S : Type*} [Fintype S] [DecidableEq S]
    {σ' : SortedSignature S} (C : SortedCircuit σ') (hcf : C.CopyFree) (v : Fin C.size) :
    (C.toSortedTermGate hcf v).depth ≤ C.graph.nodeDepth C.acyclic v := by
  -- Use the tree isomorphism `unfoldTree_iso_toTree` and the general nodeDepth/term depth link
  induction v using (C.graph.isAcyclic_iff_wf.mp C.acyclic).induction with
  | h v ih =>
      have hwt := C.wellTyped v
      cases hl : C.gateLabel v with
      | copy => exact absurd hl (hcf v)
      | op f =>
          rw [hl] at hwt
          rcases hwt with ⟨hsort, hsucc⟩
          let w : Fin (σ'.arity f) → Fin C.size := fun i =>
            Classical.choose (by
              have hi := hsucc ⟨i.val, lt_of_lt_of_le i.isLt
                ((σ'.arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩
              rwa [dite_eq_left i.isLt] at hi)
          have hw : ∀ i, C.graph.succ v ⟨i.val, lt_of_lt_of_le i.isLt
              ((σ'.arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ = some (w i) ∧
              C.gateSort (w i) = σ'.argSort f i := fun i =>
            Classical.choose_spec (by
              have hi := hsucc ⟨i.val, lt_of_lt_of_le i.isLt
                ((σ'.arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩
              rwa [dite_eq_left i.isLt] at hi)
          -- Compare depths via `toTree` isomorphism!
          -- Better: directly evaluate `SortedTerm.depth` from `eval_toSortedTermGate` in depth alg!
          let depthAlg : SortedAlgebra σ' :=
            { Carrier := fun _ => ℕ
              nonemptyCarrier := fun _ => ⟨0⟩
              evalOp := fun g args =>
                if σ'.arity g = 0 then 0 else 1 + Finset.univ.sup args }
          have hdep_eval : ∀ {s : S} (u : SortedTerm σ' s), u.eval depthAlg = u.depth := by
            intro s u
            induction u with
            | app g args ihu =>
                simp only [SortedTerm.eval_app, SortedTerm.depth_app, depthAlg]
                split_ifs with h0
                · rfl
                · congr 1; refine Finset.sup_congr rfl fun i _ => ihu i
          rw [← hdep_eval, C.eval_toSortedTermGate depthAlg hcf v,
            C.evalGate_op depthAlg v f hl hsort w (fun i => (hw i).1) (fun i => (hw i).2)]
          have hcast_id : ∀ {s₁ s₂ : S} (h : s₁ = s₂) (m : ℕ),
              SortedCircuit.castSort depthAlg h m = m := by rintro _ _ rfl _; rfl
          rw [hcast_id]
          dsimp only [depthAlg]
          split_ifs with h0
          · exact Nat.zero_le _
          · rw [C.graph.nodeDepth_eq C.acyclic v]
            have hne : (Finset.univ : Finset (Fin (σ'.arity f))).Nonempty :=
              ⟨⟨0, Nat.pos_of_ne_zero h0⟩, Finset.mem_univ _⟩
            have hsup_le : ∀ i : Fin (σ'.arity f),
                1 + (SortedCircuit.castSort depthAlg (hw i).2 (C.evalGate depthAlg (w i))) ≤
                  Finset.univ.sup fun j : Fin (max 1 σ'.maxRank) =>
                    match C.graph.succ v j with
                    | none => 0
                    | some u => 1 + C.graph.nodeDepth C.acyclic u := by
              intro i
              rw [hcast_id, ← C.eval_toSortedTermGate depthAlg hcf (w i), hdep_eval]
              let j : Fin (max 1 σ'.maxRank) :=
                ⟨i.val, lt_of_lt_of_le i.isLt
                  ((σ'.arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩
              refine le_trans (Nat.add_le_add_left (ih (w i) ⟨j, (hw i).1⟩) 1) ?_
              refine le_trans ?_ (Finset.le_sup (Finset.mem_univ j))
              rw [(hw i).1]
            obtain ⟨i₀, hi0⟩ := hne
            set S := Finset.univ.sup fun j : Fin (max 1 σ'.maxRank) =>
                match C.graph.succ v j with
                | none => 0
                | some u => 1 + C.graph.nodeDepth C.acyclic u
            set X := Finset.univ.sup fun i : Fin (σ'.arity f) =>
                (SortedCircuit.castSort depthAlg (hw i).2 (C.evalGate depthAlg (w i)) : ℕ)
            have h1 : 1 ≤ S := le_trans (Nat.le_add_right 1 _) (hsup_le i₀)
            have h2 : X ≤ S - 1 :=
              Finset.sup_le fun i _ => Nat.le_sub_of_add_le' (hsup_le i)
            have h3 : 1 + X ≤ S := by omega
            exact h3.trans (le_of_eq (Finset.sup_congr rfl fun j _ => by
              cases C.graph.succ v j <;> rfl))

theorem SortedCircuit.depth_toSortedTerm_le {S : Type*} [Fintype S] [DecidableEq S]
    {σ' : SortedSignature S} (C : SortedCircuit σ') (hcf : C.CopyFree) :
    (C.toSortedTerm hcf).depth ≤ C.depth := by
  rw [C.toSortedTerm_eq_gate hcf, SortedCircuit.depth_eq_dagDepth, KOrderedGraph.dagDepth_eq_sup]
  exact (C.depth_toSortedTermGate_le hcf C.out).trans (Finset.le_sup (Finset.mem_univ C.out))

theorem Term.balancedTerm_depth_le (t : Term σ) :
    t.balancedTerm.depth ≤ t.balancedTSLP.circuit.depth := by
  have hcast : ∀ {s₁ s₂ : TslpSort} (h : s₁ = s₂) (u : SortedTerm (tslpSignature σ) s₁),
      (h ▸ u).depth = u.depth := by rintro _ _ rfl _; rfl
  unfold Term.balancedTerm
  rw [hcast, SortedCircuit.depth_eq_dagDepth, KOrderedGraph.dagDepth_eq_sup]
  exact (t.balancedTSLP.circuit.depth_toSortedTermGate_le t.balancedTSLP.copyFree
    t.balancedTSLP.circuit.out).trans (Finset.le_sup (Finset.mem_univ t.balancedTSLP.circuit.out))

private theorem eq_of_toAncOrderedStruct_eq {k n : ℕ} {A : Type*}
    {T₁ T₂ : KOrderedTree k A n} (hEq : T₁.toAncOrderedStruct = T₂.toAncOrderedStruct) :
    T₁ = T₂ := by
  have hS : T₁.toAncStructure = T₂.toAncStructure := by
    have h1 : ∀ {M₁ M₂ : OrderedStruct (treeAncLanguage k A)} (h : M₁ = M₂),
        M₁.size = n → M₂.size = n →
        @HEq ((treeAncLanguage k A).Structure (Fin M₁.size)) M₁.input
             ((treeAncLanguage k A).Structure (Fin M₂.size)) M₂.input := by
      rintro _ _ rfl _ _; exact HEq.rfl
    exact eq_of_heq (h1 hEq rfl rfl)
  cases T₁ with | mk g1 r1 a1 ed1 rn1 up1 =>
  cases T₂ with | mk g2 r2 a2 ed2 rn2 up2 =>
  cases g1 with | mk p1 s1 l1 =>
  cases g2 with | mk p2 s2 l2 =>
  have hsucc : s1 = s2 := by
    funext u i
    cases h1s : s1 u i with
    | none =>
        cases h2s : s2 u i with
        | none => rfl
        | some v =>
            have hrel : s1 u i = some v ↔ s2 u i = some v :=
              iff_of_eq (congrArg (fun (S : (treeAncLanguage k A).Structure (Fin n)) =>
                @RelMap (treeAncLanguage k A) (Fin n) S 2 (TreeAncRel.edge i) ![u, v]) hS)
            rw [h1s, h2s] at hrel; simp at hrel
    | some v =>
        have hrel : s1 u i = some v ↔ s2 u i = some v :=
          iff_of_eq (congrArg (fun (S : (treeAncLanguage k A).Structure (Fin n)) =>
            @RelMap (treeAncLanguage k A) (Fin n) S 2 (TreeAncRel.edge i) ![u, v]) hS)
        rw [h1s] at hrel; exact (hrel.mp rfl).symm
  have hlab : l1 = l2 := by
    funext u a
    exact propext (iff_of_eq (congrArg (fun (S : (treeAncLanguage k A).Structure (Fin n)) =>
      @RelMap (treeAncLanguage k A) (Fin n) S 1 (TreeAncRel.label a) ![u]) hS))
  have hrt : r1 = r2 := by
    by_contra hne
    obtain ⟨u, ⟨i, hi⟩, _⟩ := up1 r2 (Ne.symm hne)
    rw [hsucc] at hi; exact rn2 u i hi
  subst hsucc; subst hlab; subst hrt; rfl

theorem Term.balancedTSLPTree_dagDepth (t : Term σ) :
    t.balancedTSLPTree.dagDepth t.balancedTSLPTree.acyclic =
      t.toTree.arbNormalFormHierDef.depth := by
  unfold Term.balancedTSLPTree
  exact HierarchicalDef.tslpTree_dagDepth _ _ _

theorem Term.balancedTSLPTree_label_unique (t : Term σ)
    (v : Fin t.toTree.arbNormalFormHierDef.patCodes.card) {op₁ op₂ : TslpOp σ}
    (h1 : t.balancedTSLPTree.label v (.op op₁)) (h2 : t.balancedTSLPTree.label v (.op op₂)) :
    op₁ = op₂ := by
  unfold Term.balancedTSLPTree at h1 h2
  rw [HierarchicalDef.tslpTree_label_iff] at h1 h2
  have h3 := h1.trans h2.symm
  injection h3

theorem term_eq_of_toWordOrderedStruct_eq {σ : RankedAlphabet} {t₁ t₂ : Term σ}
    (heq : t₁.toWordOrderedStruct = t₂.toWordOrderedStruct) : t₁ = t₂ := by
  have h1 := SortedTerm.termWordToAncInterp_map σ.toSortedSignature t₁.toSortedTerm
  have h2 := SortedTerm.termWordToAncInterp_map σ.toSortedSignature t₂.toSortedTerm
  have hcast : ∀ {M₁ M₂ : OrderedStruct (wordLanguage (SortedTermToken σ.toSortedSignature))}
      (h : M₁ = M₂) (h1 : 0 < (SortedTerm.termWordToAncInterp σ.toSortedSignature).card M₁)
      (h2 : 0 < (SortedTerm.termWordToAncInterp σ.toSortedSignature).card M₂),
      (SortedTerm.termWordToAncInterp σ.toSortedSignature).mapOfPos M₁ h1 =
        (SortedTerm.termWordToAncInterp σ.toSortedSignature).mapOfPos M₂ h2 := by
    rintro _ _ rfl _ _; rfl
  have hanc : t₁.toTree.toAncOrderedStruct = t₂.toTree.toAncOrderedStruct :=
    h1.2.symm.trans ((hcast heq h1.1 h2.1).trans h2.2)
  have hsub : ∀ {n₁ n₂ : ℕ} (T₁ : KOrderedTree σ.maxRank σ.Sym n₁)
      (T₂ : KOrderedTree σ.maxRank σ.Sym n₂)
      (hT1 : IsRankedTermTree σ T₁) (hT2 : IsRankedTermTree σ T₂),
      T₁.toAncOrderedStruct = T₂.toAncOrderedStruct →
      T₁.subtermAt hT1 T₁.root = T₂.subtermAt hT2 T₂.root := by
    intro n₁ n₂ T₁ T₂ hT1 hT2 hEq
    have hn : n₁ = n₂ := congrArg OrderedStruct.size hEq
    subst hn
    have hTeq : T₁ = T₂ := eq_of_toAncOrderedStruct_eq hEq
    subst hTeq; rfl
  have hres := hsub t₁.toTree t₂.toTree t₁.toTree_isRankedTermTree t₂.toTree_isRankedTermTree hanc
  rwa [Term.subtermAt_toTree_root, Term.subtermAt_toTree_root] at hres

/-- FOM-computability of the uncompacted TSLP tree `t.balancedTSLPTree` (in ancestor
representation) from the parenthesized term string `t.toWordOrderedStruct`. -/
theorem Term.balancedTSLPTree_fomComputable (σ : RankedAlphabet) :
    FOMComputableOn
      (fun M : OrderedStruct (wordLanguage (SortedTermToken σ.toSortedSignature)) =>
        ∃ t : Term σ, M = t.toWordOrderedStruct)
      (fun _M hM => (Classical.choose hM).balancedTSLPTree.toAncOrderedStruct) := by
  have h1 := Term.term_to_anc_fomComputable σ
  obtain ⟨h2, _, _, _⟩ := normalFormHierDef_fomComputable σ.maxRank σ.Sym
  let Q_anc : OrderedStruct (treeAncLanguage σ.maxRank σ.Sym) → Prop :=
    fun M => ∃ T : KOrderedTree σ.maxRank σ.Sym M.size, M = T.toAncOrderedStruct
  let Q_hd : OrderedStruct (hierDefLanguage σ.maxRank σ.Sym) → Prop :=
    fun M => ∃ (T : KOrderedTree σ.maxRank σ.Sym M.size) (P : HierarchicalDef T),
      IsRankedTermTree σ T ∧ P.IsNormalForm ∧ M = P.toOrderedStruct
  have h3 : FOMComputableOn Q_hd (fun _M hM =>
      let T := Classical.choose hM
      let P := Classical.choose (Classical.choose_spec hM)
      let hT := (Classical.choose_spec (Classical.choose_spec hM)).1
      let hNF := (Classical.choose_spec (Classical.choose_spec hM)).2.1
      (P.tslpTree hT hNF).toAncOrderedStruct) := by
    refine FOMComputableOn.of_interp (hierDefToTSLPTreeInterp σ) (fun M hM => ?_) (fun M hM => ?_)
    · have hMeq := (Classical.choose_spec (Classical.choose_spec hM)).2.2
      rw [hMeq]
      exact (hierDefToTSLPTreeInterp_map
        (Classical.choose (Classical.choose_spec hM))
        (Classical.choose_spec (Classical.choose_spec hM)).1
        (Classical.choose_spec (Classical.choose_spec hM)).2.1).1
    · have hMeq := (Classical.choose_spec (Classical.choose_spec hM)).2.2
      obtain ⟨hpos, hmap⟩ := hierDefToTSLPTreeInterp_map
        (Classical.choose (Classical.choose_spec hM))
        (Classical.choose_spec (Classical.choose_spec hM)).1
        (Classical.choose_spec (Classical.choose_spec hM)).2.1
      have hcast : ∀ {M₁ M₂ : OrderedStruct (hierDefLanguage σ.maxRank σ.Sym)} (h : M₁ = M₂)
          (h1 : 0 < (hierDefToTSLPTreeInterp σ).card M₁)
          (h2 : 0 < (hierDefToTSLPTreeInterp σ).card M₂),
          (hierDefToTSLPTreeInterp σ).mapOfPos M₁ h1 =
            (hierDefToTSLPTreeInterp σ).mapOfPos M₂ h2 := by rintro _ _ rfl _ _; rfl
      exact (hcast hMeq _ hpos).trans hmap
  -- Step 1 ∘ Step 2: `t.toWordOrderedStruct ↦ t.toTree.arbNormalFormHierDef.toOrderedStruct`
  have h12 : FOMComputableOn
      (fun M : OrderedStruct (wordLanguage (SortedTermToken σ.toSortedSignature)) =>
        ∃ t : Term σ, M = t.toWordOrderedStruct)
      (fun _M hM => (Classical.choose hM).toTree.arbNormalFormHierDef.toOrderedStruct) := by
    have hcomp := h1.comp (Q := Q_anc) (fun _M hM => ⟨(Classical.choose hM).toTree, rfl⟩) h2
    obtain ⟨d, I, hI, hmap⟩ := hcomp
    refine ⟨d, I, hI, fun M hM => (hmap M hM).trans ?_⟩
    set t := Classical.choose hM
    have hQ : Q_anc t.toAncOrderedStruct := ⟨t.toTree, rfl⟩
    have hTeq : t.toTree.toAncOrderedStruct = (Classical.choose hQ).toAncOrderedStruct :=
      Classical.choose_spec hQ
    have hnf : ∀ {n₁ n₂ : ℕ} (T₁ : KOrderedTree σ.maxRank σ.Sym n₁)
        (T₂ : KOrderedTree σ.maxRank σ.Sym n₂),
        T₁.toAncOrderedStruct = T₂.toAncOrderedStruct →
        T₁.arbNormalFormHierDef.toOrderedStruct = T₂.arbNormalFormHierDef.toOrderedStruct := by
      intro n₁ n₂ T₁ T₂ hEq
      have hn : n₁ = n₂ := congrArg OrderedStruct.size hEq
      subst hn
      rw [eq_of_toAncOrderedStruct_eq hEq]
    exact hnf _ _ hTeq.symm
  -- Step (1 ∘ 2) ∘ Step 3: `t.toWordOrderedStruct ↦ t.balancedTSLPTree.toAncOrderedStruct`
  have hcomp := h12.comp (Q := Q_hd)
    (fun _M hM => ⟨(Classical.choose hM).toTree, (Classical.choose hM).toTree.arbNormalFormHierDef,
      (Classical.choose hM).toTree_isRankedTermTree,
      arbNormalFormHierDef_isNormalForm (Classical.choose hM).toTree, rfl⟩) h3
  obtain ⟨d, I, hI, hmap⟩ := hcomp
  refine ⟨d, I, hI, fun M hM => (hmap M hM).trans ?_⟩
  set t := Classical.choose hM
  have hQ : Q_hd t.toTree.arbNormalFormHierDef.toOrderedStruct :=
    ⟨t.toTree, t.toTree.arbNormalFormHierDef, t.toTree_isRankedTermTree,
      arbNormalFormHierDef_isNormalForm t.toTree, rfl⟩
  have hEq := (Classical.choose_spec (Classical.choose_spec hQ)).2.2
  obtain ⟨hpos1, hm1⟩ := hierDefToTSLPTreeInterp_map
    (Classical.choose (Classical.choose_spec hQ))
    (Classical.choose_spec (Classical.choose_spec hQ)).1
    (Classical.choose_spec (Classical.choose_spec hQ)).2.1
  obtain ⟨hpos2, hm2⟩ := hierDefToTSLPTreeInterp_map
    t.toTree.arbNormalFormHierDef t.toTree_isRankedTermTree
    (arbNormalFormHierDef_isNormalForm t.toTree)
  have hcast : ∀ {M₁ M₂ : OrderedStruct (hierDefLanguage σ.maxRank σ.Sym)} (h : M₁ = M₂)
      (h1 : 0 < (hierDefToTSLPTreeInterp σ).card M₁)
      (h2 : 0 < (hierDefToTSLPTreeInterp σ).card M₂),
      (hierDefToTSLPTreeInterp σ).mapOfPos M₁ h1 =
        (hierDefToTSLPTreeInterp σ).mapOfPos M₂ h2 := by rintro _ _ rfl _ _; rfl
  exact hm1.symm.trans ((hcast hEq.symm hpos1 hpos2).trans hm2)

/-- Helper: `t.balancedTSLP.circuit.toECOrderedStruct` is FOM-computable from
`t.toWordOrderedStruct`. -/
theorem Term.balancedTSLP_fomComputable (σ : RankedAlphabet) :
    FOMComputableOn
      (fun M : OrderedStruct (wordLanguage (SortedTermToken σ.toSortedSignature)) =>
        ∃ t : Term σ, M = t.toWordOrderedStruct)
      (fun _M hM => (Classical.choose hM).balancedTSLP.circuit.toECOrderedStruct) := by
  let k' := max 1 (tslpSignature σ).maxRank
  let A' := CircuitLabel (tslpSignature σ)
  let Q_t : OrderedStruct (treeAncLanguage k' A') → Prop :=
    fun M => ∃ T : KOrderedTree k' A' M.size, M = T.toAncOrderedStruct
  have h1 := Term.balancedTSLPTree_fomComputable σ
  have h2 := minDagPointed_fomComputable k' A'
  have hcomp := h1.comp (Q := Q_t) (fun _M hM => ⟨(Classical.choose hM).balancedTSLPTree, rfl⟩) h2
  obtain ⟨d, I, hI, hmap⟩ := hcomp
  refine ⟨d, I, hI, fun M hM => (hmap M hM).trans ?_⟩
  set t := Classical.choose hM
  have hQ : Q_t t.balancedTSLPTree.toAncOrderedStruct := ⟨t.balancedTSLPTree, rfl⟩
  have hEq := Classical.choose_spec hQ
  obtain ⟨hpos1, hm1⟩ := minDagPointedInterp_map (Classical.choose hQ)
  obtain ⟨hpos2, hm2⟩ := minDagPointedInterp_map t.balancedTSLPTree
  have hcast : ∀ {M₁ M₂ : OrderedStruct (treeAncLanguage k' A')} (h : M₁ = M₂)
      (h1 : 0 < (minDagPointedInterp k' A').card M₁)
      (h2 : 0 < (minDagPointedInterp k' A').card M₂),
      (minDagPointedInterp k' A').mapOfPos M₁ h1 =
        (minDagPointedInterp k' A').mapOfPos M₂ h2 := by rintro _ _ rfl _ _; rfl
  dsimp only
  rw [t.balancedTSLP_toECOrderedStruct]
  exact hm1.symm.trans ((hcast hEq.symm hpos1 hpos2).trans hm2)

/-- Helper: size and depth bounds for `t.balancedTSLP`. -/
theorem Term.balancedTSLP_bounds (σ : RankedAlphabet) :
    ∃ C_s C_d : ℕ, ∀ t : Term σ,
      t.balancedTSLP.circuit.size ≤ C_s * (t.size / max 1 (Nat.log 2 t.size)) ∧
      t.balancedTSLP.circuit.depth ≤ C_d * (Nat.log 2 t.size + 1) := by
  obtain ⟨_, C_d, C_s, hB⟩ := normalFormHierDef_fomComputable σ.maxRank σ.Sym
  refine ⟨C_s, C_d, fun t => ?_⟩
  obtain ⟨_, hd, hi⟩ := hB t.toTree
  conv_rhs at hd => rw [t.toSortedTerm_size]
  conv_rhs at hi => rw [t.toSortedTerm_size]
  refine ⟨?_, ?_⟩
  · exact (t.toTree.arbNormalFormHierDef.tslpOfNormalForm_size_le t.toTree_isRankedTermTree
      (arbNormalFormHierDef_isNormalForm t.toTree)).trans hi
  · exact (t.toTree.arbNormalFormHierDef.tslpOfNormalForm_depth_le t.toTree_isRankedTermTree
      (arbNormalFormHierDef_isNormalForm t.toTree)).trans hd

/-! ### Theorem 5.2 (`thm:main-tslp`): Universal tree balancing theorem (TSLP form) -/

/-- **Theorem 5.2 (`thm:main-tslp`, universal balancing theorem)**: Given a term `t` over a finite
ranked alphabet `Σ` of size `n`, one can compute in FOM (hence DLOGTIME-uniform `TC⁰`) a
normal-form TSLP `t.balancedTSLP` (a copy-free circuit over `𝒜(Σ)` in EC-representation) evaluating
to `t` of size `O(n / log n)` and depth `O(log n)`. -/
theorem universal_tree_balancing_tslp (σ : RankedAlphabet) :
    FOMComputableOn
      (fun M : OrderedStruct (wordLanguage (SortedTermToken σ.toSortedSignature)) =>
        ∃ t : Term σ, M = t.toWordOrderedStruct)
      (fun _M hM => (Classical.choose hM).balancedTSLP.circuit.toECOrderedStruct) ∧
    (∀ [Nonempty (Term σ)] (t : Term σ), t.balancedTSLP.evalTerm = t) ∧
    ∃ C_s C_d : ℕ, ∀ t : Term σ,
      t.balancedTSLP.circuit.size ≤ C_s * (t.size / max 1 (Nat.log 2 t.size)) ∧
      t.balancedTSLP.circuit.depth ≤ C_d * (Nat.log 2 t.size + 1) :=
  ⟨Term.balancedTSLP_fomComputable σ, fun {_} t => t.balancedTSLP_evalTerm,
    Term.balancedTSLP_bounds σ⟩

/-- DLOGTIME-uniform `TC⁰` circuit formulation of **Theorem 5.2 (`thm:main-tslp`)** on fixed-width
binary encodings of term token strings. -/
theorem universal_tree_balancing_tslp_tc0 (σ : RankedAlphabet) :
    Nonempty (UniformTC0StructTransform (SortedTermToken σ.toSortedSignature)
      (ecLanguage (max 1 (tslpSignature σ).maxRank) (Option (CircuitLabel (tslpSignature σ))))
      (fun w => ∃ t : Term σ, w = t.toTokens)
      (fun _w _hw hP => (Classical.choose hP).balancedTSLP.circuit.toECOrderedStruct)) := by
  refine (Term.balancedTSLP_fomComputable σ).toUniformTC0StructTransform
    (fun w hw hP => ⟨Classical.choose hP, by
      have hweq := Classical.choose_spec hP
      have hcast : ∀ {w₁ w₂ : List (SortedTermToken σ.toSortedSignature)} (h : w₁ = w₂)
          (h1 : 0 < w₁.length) (h2 : 0 < w₂.length),
          listWordOrderedStruct w₁ h1 = listWordOrderedStruct w₂ h2 := by
        rintro _ _ rfl _ _; rfl
      exact hcast hweq hw (Classical.choose hP).toSortedTerm.toTokens_length_pos⟩)
    (fun w hw hP => by
      set t := Classical.choose hP
      have ht : listWordOrderedStruct w hw = t.toWordOrderedStruct := by
        have hweq := Classical.choose_spec hP
        have hcast : ∀ {w₁ w₂ : List (SortedTermToken σ.toSortedSignature)} (h : w₁ = w₂)
            (h1 : 0 < w₁.length) (h2 : 0 < w₂.length),
            listWordOrderedStruct w₁ h1 = listWordOrderedStruct w₂ h2 := by
          rintro _ _ rfl _ _; rfl
        exact hcast hweq hw t.toSortedTerm.toTokens_length_pos
      have hEx : ∃ t' : Term σ, listWordOrderedStruct w hw = t'.toWordOrderedStruct := ⟨t, ht⟩
      have heq : (Classical.choose hEx).toWordOrderedStruct = t.toWordOrderedStruct :=
        (Classical.choose_spec hEx).symm.trans ht
      rw [term_eq_of_toWordOrderedStruct_eq heq])

/-! ### Theorem 5.4 (`thm:main-algebra`): Universal balancing over an arbitrary algebra `𝒜` -/

/-- **Theorem 5.4 (`thm:main-algebra`)**: For every algebra `𝒜` over a finite ranked alphabet `Σ`,
given a term `t` of size `n`, one can compute in FOM (hence DLOGTIME-uniform `TC⁰`) an equivalent
copy-free circuit over `ℱ(𝒜)` (`t.balancedTSLP.circuit`) in EC-representation of size
`O(n / log n)` and depth `O(log n)`. -/
theorem universal_tree_balancing_algebra (σ : RankedAlphabet) :
    FOMComputableOn
      (fun M : OrderedStruct (wordLanguage (SortedTermToken σ.toSortedSignature)) =>
        ∃ t : Term σ, M = t.toWordOrderedStruct)
      (fun _M hM => (Classical.choose hM).balancedTSLP.circuit.toECOrderedStruct) ∧
    (∀ (𝒜 : Algebra σ) (t : Term σ),
      (SortedCircuit.castSort (linearFuncAlgebra 𝒜) t.balancedTSLP.out_sort
        (t.balancedTSLP.circuit.eval (linearFuncAlgebra 𝒜)) : 𝒜.Carrier) = t.eval 𝒜) ∧
    ∃ C_s C_d : ℕ, ∀ t : Term σ,
      t.balancedTSLP.circuit.size ≤ C_s * (t.size / max 1 (Nat.log 2 t.size)) ∧
      t.balancedTSLP.circuit.depth ≤ C_d * (Nat.log 2 t.size + 1) :=
  ⟨Term.balancedTSLP_fomComputable σ, fun 𝒜 t => t.balancedTSLP_eval_linearFuncAlgebra 𝒜,
    Term.balancedTSLP_bounds σ⟩

/-- DLOGTIME-uniform `TC⁰` circuit formulation of **Theorem 5.4 (`thm:main-algebra`)**. -/
theorem universal_tree_balancing_algebra_tc0 (σ : RankedAlphabet) :
    Nonempty (UniformTC0StructTransform (SortedTermToken σ.toSortedSignature)
      (ecLanguage (max 1 (tslpSignature σ).maxRank) (Option (CircuitLabel (tslpSignature σ))))
      (fun w => ∃ t : Term σ, w = t.toTokens)
      (fun _w _hw hP => (Classical.choose hP).balancedTSLP.circuit.toECOrderedStruct)) ∧
    (∀ (𝒜 : Algebra σ) (t : Term σ),
      (SortedCircuit.castSort (linearFuncAlgebra 𝒜) t.balancedTSLP.out_sort
        (t.balancedTSLP.circuit.eval (linearFuncAlgebra 𝒜)) : 𝒜.Carrier) = t.eval 𝒜) :=
  ⟨universal_tree_balancing_tslp_tc0 σ, fun 𝒜 t => t.balancedTSLP_eval_linearFuncAlgebra 𝒜⟩

/-! ### Theorem 5.5 (`thm:main-algebra-term`): Balancing to a log-depth term over `ℱ(𝒜)` -/

/-- 1-dimensional FO interpretation projecting a TSLP circuit tree
`treeAncLanguage (max 1 (tslpSignature σ).maxRank) (CircuitLabel (tslpSignature σ))`
to `treeAncLanguage (tslpSignature σ).maxRank (tslpSignature σ).Op`. -/
private noncomputable def tslpProjTreeInterp (σ : RankedAlphabet) :
    FOMInterp (treeAncLanguage (max 1 (tslpSignature σ).maxRank) (CircuitLabel (tslpSignature σ)))
      (treeAncLanguage (tslpSignature σ).maxRank (tslpSignature σ).Op) 1 where
  domain := .top
  rel {r} R := match r, R with
    | _, .edge i =>
        FOMFormula.inputRel
          (L := treeAncLanguage (max 1 (tslpSignature σ).maxRank) (CircuitLabel (tslpSignature σ)))
          (TreeAncRel.edge ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_right 1 _)⟩)
          (fun j : Fin 2 => if j.val = 0 then (0, 0) else (1, 0))
    | _, .label f =>
        FOMFormula.inputRel
          (L := treeAncLanguage (max 1 (tslpSignature σ).maxRank) (CircuitLabel (tslpSignature σ)))
          (TreeAncRel.label (.op f)) fun _ => (0, 0)
    | _, .anc =>
        FOMFormula.inputRel
          (L := treeAncLanguage (max 1 (tslpSignature σ).maxRank) (CircuitLabel (tslpSignature σ)))
          TreeAncRel.anc (fun j : Fin 2 => if j.val = 0 then (0, 0) else (1, 0))

theorem tslp_no_extra {n : ℕ}
    (T : KOrderedTree (max 1 (tslpSignature σ).maxRank) (CircuitLabel (tslpSignature σ)) n) :
    ∀ u (i : Fin (max 1 (tslpSignature σ).maxRank)),
      ¬ i.val < (tslpSignature σ).maxRank → T.succ u i = none := by
  intro u i hge
  have h2 : 2 ≤ (tslpSignature σ).maxRank := by
    have hsub := (tslpSignature σ).arity_le_maxRank .sub
    simpa [tslpSignature_arity_sub] using hsub
  have := i.isLt
  omega

private theorem tslpProjTreeInterp_map {n : ℕ}
    (T : KOrderedTree (max 1 (tslpSignature σ).maxRank) (CircuitLabel (tslpSignature σ)) n) :
    ∃ hpos : 0 < (tslpProjTreeInterp σ).card T.toAncOrderedStruct,
      (tslpProjTreeInterp σ).mapOfPos T.toAncOrderedStruct hpos =
        (SortedCircuit.projCircuitTree T (tslp_no_extra T)).toAncOrderedStruct := by
  let _ : (treeAncLanguage (max 1 (tslpSignature σ).maxRank)
      (CircuitLabel (tslpSignature σ))).Structure (Fin T.toAncOrderedStruct.size) :=
    T.toAncOrderedStruct.input
  obtain ⟨hc, hu⟩ := FOMInterp.unrank_eq_of_strictMono (I := tslpProjTreeInterp σ)
    (M := T.toAncOrderedStruct) (fun v _ => (v : Fin T.toAncOrderedStruct.size))
    (fun _ => by simp [tslpProjTreeInterp])
    (fun x _ => ⟨x 0, funext fun j => Subsingleton.elim j 0 ▸ rfl⟩)
    (fun u v huv => by
      have h1 : lexRank (fun _ : Fin 1 => (u : Fin T.toAncOrderedStruct.size)) = u.val := by
        simp [lexRank_apply]
      have h2 : lexRank (fun _ : Fin 1 => (v : Fin T.toAncOrderedStruct.size)) = v.val := by
        simp [lexRank_apply]
      dsimp only; rw [h1, h2]; exact Fin.lt_def.mp huv)
  have hc' : (tslpProjTreeInterp σ).card T.toAncOrderedStruct = n := hc
  refine ⟨hc'.symm ▸ T.size_pos, OrderedStruct.ext hc' fun {r} R x => ?_⟩
  let x' : Fin r → Fin n := fun j => Fin.cast hc' (x j)
  have hux : ∀ j : Fin r, (tslpProjTreeInterp σ).unrank T.toAncOrderedStruct (x j) 0 =
      x' j := fun j => congrFun (hu (x j)) 0
  have hanc : ∀ u v, (SortedCircuit.projCircuitTree T (tslp_no_extra T)).Anc u v ↔ T.Anc u v := by
    intro u v
    have h1 : ∀ a b, (SortedCircuit.projCircuitTree T (tslp_no_extra T)).Edge a b ↔ T.Edge a b :=
      fun a b => by
        constructor
        · rintro ⟨i, hi⟩
          rw [SortedCircuit.projCircuitTree_succ] at hi
          exact ⟨_, hi⟩
        · rintro ⟨i, hi⟩
          have hilt : i.val < (tslpSignature σ).maxRank := by
            by_contra hge; exact Option.some_ne_none b (hi.symm.trans (tslp_no_extra T a i hge))
          exact ⟨⟨i.val, hilt⟩, by rw [SortedCircuit.projCircuitTree_succ]; exact hi⟩
    constructor
    · intro h; induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ e ih => exact Relation.ReflTransGen.tail ih ((h1 _ _).mp e)
    · intro h; induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ e ih => exact Relation.ReflTransGen.tail ih ((h1 _ _).mpr e)
  cases R with
  | edge i =>
      have hlhs : @RelMap (treeAncLanguage _ _) _
          ((tslpProjTreeInterp σ).targetStructure T.toAncOrderedStruct) 2 (TreeAncRel.edge i) x ↔
          T.succ (x' 0) ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_right 1 _)⟩ = some (x' 1) := by
        refine (FOMFormula.realize_inputRel
          (L := treeAncLanguage (max 1 (tslpSignature σ).maxRank)
            (CircuitLabel (tslpSignature σ)))
          (TreeAncRel.edge _) _ _).trans ?_
        change T.succ ((tslpProjTreeInterp σ).unrank T.toAncOrderedStruct (x 0) 0) _ =
          some ((tslpProjTreeInterp σ).unrank T.toAncOrderedStruct (x 1) 0) ↔ _
        rw [hux 0, hux 1]; rfl
      have hrhs : @RelMap (treeAncLanguage _ _) _
          (SortedCircuit.projCircuitTree T (tslp_no_extra T)).toAncStructure 2
          (TreeAncRel.edge i) (Fin.cast hc' ∘ x) ↔
          (SortedCircuit.projCircuitTree T (tslp_no_extra T)).succ (x' 0) i = some (x' 1) :=
        Iff.rfl
      refine hlhs.trans (Iff.trans ?_ hrhs.symm)
      rw [SortedCircuit.projCircuitTree_succ]
  | label f =>
      have hlhs : @RelMap (treeAncLanguage _ _) _
          ((tslpProjTreeInterp σ).targetStructure T.toAncOrderedStruct) 1
          (TreeAncRel.label f) x ↔ T.label (x' 0) (.op f) := by
        refine (FOMFormula.realize_inputRel
          (L := treeAncLanguage (max 1 (tslpSignature σ).maxRank)
            (CircuitLabel (tslpSignature σ)))
          (TreeAncRel.label (.op f)) _ _).trans ?_
        change T.label ((tslpProjTreeInterp σ).unrank T.toAncOrderedStruct (x 0) 0) (.op f) ↔ _
        rw [hux 0]
      have hrhs : @RelMap (treeAncLanguage _ _) _
          (SortedCircuit.projCircuitTree T (tslp_no_extra T)).toAncStructure 1
          (TreeAncRel.label f) (Fin.cast hc' ∘ x) ↔
          (SortedCircuit.projCircuitTree T (tslp_no_extra T)).label (x' 0) f := Iff.rfl
      refine hlhs.trans (Iff.trans ?_ hrhs.symm)
      rw [SortedCircuit.projCircuitTree_label]
  | anc =>
      have hlhs : @RelMap (treeAncLanguage _ _) _
          ((tslpProjTreeInterp σ).targetStructure T.toAncOrderedStruct) 2 TreeAncRel.anc x ↔
          T.Anc (x' 0) (x' 1) := by
        refine (FOMFormula.realize_inputRel
          (L := treeAncLanguage (max 1 (tslpSignature σ).maxRank)
            (CircuitLabel (tslpSignature σ)))
          TreeAncRel.anc _ _).trans ?_
        change T.Anc ((tslpProjTreeInterp σ).unrank T.toAncOrderedStruct (x 0) 0)
          ((tslpProjTreeInterp σ).unrank T.toAncOrderedStruct (x 1) 0) ↔ _
        rw [hux 0, hux 1]
      have hrhs : @RelMap (treeAncLanguage _ _) _
          (SortedCircuit.projCircuitTree T (tslp_no_extra T)).toAncStructure 2
          TreeAncRel.anc (Fin.cast hc' ∘ x) ↔
          (SortedCircuit.projCircuitTree T (tslp_no_extra T)).Anc (x' 0) (x' 1) := Iff.rfl
      exact hlhs.trans ((hanc (x' 0) (x' 1)).symm.trans hrhs.symm)

theorem Term.balancedTSLPTree_iso_balancedTerm (t : Term σ) :
    Nonempty ((SortedCircuit.projCircuitTree t.balancedTSLPTree
      (tslp_no_extra t.balancedTSLPTree)).Iso t.balancedTerm.toTree) := by
  unfold Term.balancedTSLPTree Term.balancedTerm
  unfold Term.balancedTSLP
  obtain ⟨e1⟩ := t.toTree.arbNormalFormHierDef.tslpOfNormalForm_unfold_iso
    t.toTree_isRankedTermTree (arbNormalFormHierDef_isNormalForm t.toTree)
  set G := t.toTree.arbNormalFormHierDef.tslpOfNormalForm t.toTree_isRankedTermTree
    (arbNormalFormHierDef_isNormalForm t.toTree)
  obtain ⟨e2⟩ := G.circuit.unfoldTree_iso_toTree G.copyFree G.circuit.out
  have hcast_iso : ∀ {s₁ s₂ : TslpSort} (h : s₁ = s₂) (u : SortedTerm (tslpSignature σ) s₁),
      Nonempty (u.toTree.Iso (h ▸ u).toTree) := by
    rintro _ _ rfl _; exact ⟨⟨Equiv.refl _, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩⟩
  obtain ⟨e3⟩ := hcast_iso G.out_sort (G.circuit.toSortedTermGate G.copyFree G.circuit.out)
  refine ⟨⟨e1.toEquiv.symm.trans (e2.toEquiv.trans e3.toEquiv), fun u i v => ?_, fun u f => ?_⟩⟩
  · rw [SortedCircuit.projCircuitTree_succ]
    have h1 := (e1.map_succ (e1.toEquiv.symm u)
        ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_right 1 _)⟩ (e1.toEquiv.symm v)).symm
    simp only [Equiv.apply_symm_apply] at h1
    refine h1.trans ?_
    have h2 := e2.map_succ (e1.toEquiv.symm u) i (e1.toEquiv.symm v)
    rw [SortedCircuit.projCircuitTree_succ] at h2
    exact h2.trans (e3.map_succ _ i _)
  · rw [SortedCircuit.projCircuitTree_label]
    have h1 := (e1.map_label (e1.toEquiv.symm u) (.op f)).symm
    simp only [Equiv.apply_symm_apply] at h1
    refine h1.trans ?_
    have h2 := e2.map_label (e1.toEquiv.symm u) f
    rw [SortedCircuit.projCircuitTree_label] at h2
    exact h2.trans (e3.map_label _ f)

/-- FOM-computability of `t.balancedTerm.toWordOrderedStruct` from `t.toWordOrderedStruct`. -/
theorem Term.balancedTerm_fomComputable (σ : RankedAlphabet) :
    FOMComputableOn
      (fun M : OrderedStruct (wordLanguage (SortedTermToken σ.toSortedSignature)) =>
        ∃ t : Term σ, M = t.toWordOrderedStruct)
      (fun _M hM => (Classical.choose hM).balancedTerm.toWordOrderedStruct) := by
  let k' := max 1 (tslpSignature σ).maxRank
  let A' := CircuitLabel (tslpSignature σ)
  let Q_t : OrderedStruct (treeAncLanguage k' A') → Prop :=
    fun M => ∃ T : KOrderedTree k' A' M.size, M = T.toAncOrderedStruct
  have h1 := Term.balancedTSLPTree_fomComputable σ
  have hproj : FOMComputableOn Q_t
      (fun _M hM => (SortedCircuit.projCircuitTree (Classical.choose hM)
        (tslp_no_extra (Classical.choose hM))).toAncOrderedStruct) := by
    refine FOMComputableOn.of_interp (tslpProjTreeInterp σ)
      (fun M hM => by rw [Classical.choose_spec hM]; exact (tslpProjTreeInterp_map _).1)
      (fun M hM => by
        obtain ⟨hpos, hm⟩ := tslpProjTreeInterp_map (Classical.choose hM)
        have hcast : ∀ {M₁ M₂ : OrderedStruct (treeAncLanguage k' A')} (h : M₁ = M₂)
            (h1 : 0 < (tslpProjTreeInterp σ).card M₁)
            (h2 : 0 < (tslpProjTreeInterp σ).card M₂),
            (tslpProjTreeInterp σ).mapOfPos M₁ h1 =
              (tslpProjTreeInterp σ).mapOfPos M₂ h2 := by rintro _ _ rfl _ _; rfl
        exact (hcast (Classical.choose_spec hM) _ hpos).trans hm)
  have h12 : FOMComputableOn
      (fun M : OrderedStruct (wordLanguage (SortedTermToken σ.toSortedSignature)) =>
        ∃ t : Term σ, M = t.toWordOrderedStruct)
      (fun _M hM =>
        (SortedCircuit.projCircuitTree (Classical.choose hM).balancedTSLPTree
          (tslp_no_extra (Classical.choose hM).balancedTSLPTree)).toAncOrderedStruct) := by
    have hcomp := h1.comp (Q := Q_t) (fun _M hM => ⟨(Classical.choose hM).balancedTSLPTree, rfl⟩)
      hproj
    obtain ⟨d, I, hI, hmap⟩ := hcomp
    refine ⟨d, I, hI, fun M hM => (hmap M hM).trans ?_⟩
    set t := Classical.choose hM
    have hQ : Q_t t.balancedTSLPTree.toAncOrderedStruct := ⟨t.balancedTSLPTree, rfl⟩
    have hEq := Classical.choose_spec hQ
    obtain ⟨hpos1, hm1⟩ := tslpProjTreeInterp_map (Classical.choose hQ)
    obtain ⟨hpos2, hm2⟩ := tslpProjTreeInterp_map t.balancedTSLPTree
    have hcast : ∀ {M₁ M₂ : OrderedStruct (treeAncLanguage k' A')} (h : M₁ = M₂)
        (h1 : 0 < (tslpProjTreeInterp σ).card M₁)
        (h2 : 0 < (tslpProjTreeInterp σ).card M₂),
        (tslpProjTreeInterp σ).mapOfPos M₁ h1 =
          (tslpProjTreeInterp σ).mapOfPos M₂ h2 := by rintro _ _ rfl _ _; rfl
    exact hm1.symm.trans ((hcast hEq.symm hpos1 hpos2).trans hm2)
  have hcomp := h12.comp
    (Q := fun M : OrderedStruct (treeAncLanguage (tslpSignature σ).maxRank (tslpSignature σ).Op) =>
      ∃ (u : SortedTerm (tslpSignature σ) .term)
        (T : KOrderedTree (tslpSignature σ).maxRank (tslpSignature σ).Op M.size),
        M = T.toAncOrderedStruct ∧ Nonempty (T.Iso u.toTree))
    (fun _M hM => ⟨(Classical.choose hM).balancedTerm,
      SortedCircuit.projCircuitTree (Classical.choose hM).balancedTSLPTree
        (tslp_no_extra (Classical.choose hM).balancedTSLPTree),
      rfl, (Classical.choose hM).balancedTSLPTree_iso_balancedTerm⟩)
    (SortedTerm.anc_to_termWord_fomComputable (σ := tslpSignature σ) .term)
  obtain ⟨d, I, hI, hmap⟩ := hcomp
  refine ⟨d, I, hI, fun M hM => (hmap M hM).trans ?_⟩
  set t := Classical.choose hM
  set Tp := SortedCircuit.projCircuitTree t.balancedTSLPTree (tslp_no_extra t.balancedTSLPTree)
  have hEx : ∃ (u : SortedTerm (tslpSignature σ) .term)
      (T : KOrderedTree (tslpSignature σ).maxRank (tslpSignature σ).Op Tp.toAncOrderedStruct.size),
      Tp.toAncOrderedStruct = T.toAncOrderedStruct ∧ Nonempty (T.Iso u.toTree) :=
    ⟨t.balancedTerm, Tp, rfl, t.balancedTSLPTree_iso_balancedTerm⟩
  obtain ⟨T', hT'eq, ⟨e'⟩⟩ := Classical.choose_spec hEx
  obtain ⟨e1⟩ := t.balancedTSLPTree_iso_balancedTerm
  obtain ⟨hpos1, hm1⟩ := SortedTerm.ancToTermWordInterp_map (tslpSignature σ) T'
    (Classical.choose hEx) e'
  obtain ⟨hpos2, hm2⟩ := SortedTerm.ancToTermWordInterp_map (tslpSignature σ) Tp t.balancedTerm e1
  have hcast : ∀ {M₁ M₂ : OrderedStruct (treeAncLanguage (tslpSignature σ).maxRank
      (tslpSignature σ).Op)} (h : M₁ = M₂)
      (h1 : 0 < (SortedTerm.ancToTermWordInterp (tslpSignature σ)).card M₁)
      (h2 : 0 < (SortedTerm.ancToTermWordInterp (tslpSignature σ)).card M₂),
      (SortedTerm.ancToTermWordInterp (tslpSignature σ)).mapOfPos M₁ h1 =
        (SortedTerm.ancToTermWordInterp (tslpSignature σ)).mapOfPos M₂ h2 := by
    rintro _ _ rfl _ _; rfl
  exact hm1.symm.trans ((hcast hT'eq.symm hpos1 hpos2).trans hm2)

/-- **Theorem 5.5 (`thm:main-algebra-term`)**: For every algebra `𝒜` over a finite ranked alphabet
`Σ`, given a term `t` of size `n`, one can compute in FOM (hence DLOGTIME-uniform `TC⁰`) an
equivalent term `t.balancedTerm` over `ℱ(𝒜)` of depth `O(log n)`. -/
theorem universal_tree_balancing_term (σ : RankedAlphabet) :
    FOMComputableOn
      (fun M : OrderedStruct (wordLanguage (SortedTermToken σ.toSortedSignature)) =>
        ∃ t : Term σ, M = t.toWordOrderedStruct)
      (fun _M hM => (Classical.choose hM).balancedTerm.toWordOrderedStruct) ∧
    (∀ (𝒜 : Algebra σ) (t : Term σ), t.balancedTerm.eval (linearFuncAlgebra 𝒜) = t.eval 𝒜) ∧
    ∃ C_d : ℕ, ∀ t : Term σ, t.balancedTerm.depth ≤ C_d * (Nat.log 2 t.size + 1) := by
  obtain ⟨_, C_d, hB⟩ := Term.balancedTSLP_bounds σ
  exact ⟨Term.balancedTerm_fomComputable σ, fun 𝒜 t => t.balancedTerm_eval 𝒜,
    C_d, fun t => t.balancedTerm_depth_le.trans (hB t).2⟩

/-- DLOGTIME-uniform `TC⁰` circuit formulation of **Theorem 5.5 (`thm:main-algebra-term`)**. -/
theorem universal_tree_balancing_term_tc0 (σ : RankedAlphabet) :
    Nonempty (UniformTC0StructTransform (SortedTermToken σ.toSortedSignature)
      (wordLanguage (SortedTermToken (tslpSignature σ)))
      (fun w => ∃ t : Term σ, w = t.toTokens)
      (fun _w _hw hP => (Classical.choose hP).balancedTerm.toWordOrderedStruct)) ∧
    (∀ (𝒜 : Algebra σ) (t : Term σ), t.balancedTerm.eval (linearFuncAlgebra 𝒜) = t.eval 𝒜) := by
  refine ⟨?_, fun 𝒜 t => t.balancedTerm_eval 𝒜⟩
  refine (Term.balancedTerm_fomComputable σ).toUniformTC0StructTransform
    (fun w hw hP => ⟨Classical.choose hP, by
      have hweq := Classical.choose_spec hP
      have hcast : ∀ {w₁ w₂ : List (SortedTermToken σ.toSortedSignature)} (h : w₁ = w₂)
          (h1 : 0 < w₁.length) (h2 : 0 < w₂.length),
          listWordOrderedStruct w₁ h1 = listWordOrderedStruct w₂ h2 := by
        rintro _ _ rfl _ _; rfl
      exact hcast hweq hw (Classical.choose hP).toSortedTerm.toTokens_length_pos⟩)
    (fun w hw hP => by
      set t := Classical.choose hP
      have ht : listWordOrderedStruct w hw = t.toWordOrderedStruct := by
        have hweq := Classical.choose_spec hP
        have hcast : ∀ {w₁ w₂ : List (SortedTermToken σ.toSortedSignature)} (h : w₁ = w₂)
            (h1 : 0 < w₁.length) (h2 : 0 < w₂.length),
            listWordOrderedStruct w₁ h1 = listWordOrderedStruct w₂ h2 := by
          rintro _ _ rfl _ _; rfl
        exact hcast hweq hw t.toSortedTerm.toTokens_length_pos
      have hEx : ∃ t' : Term σ, listWordOrderedStruct w hw = t'.toWordOrderedStruct := ⟨t, ht⟩
      have heq : (Classical.choose hEx).toWordOrderedStruct = t.toWordOrderedStruct :=
        (Classical.choose_spec hEx).symm.trans ht
      rw [term_eq_of_toWordOrderedStruct_eq heq])

end BalancedTSLP

end Papers.arxiv_1704_08705
