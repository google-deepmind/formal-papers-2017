module

public import Papers.arxiv_1704_01866.Classical
public import Papers.arxiv_1704_01866.Completeness
public import PaperLib.Logic.Intuitionistic.Glivenko

import Mathlib.Data.Set.Basic

/-!
# Translations: Classical $\mathsf{InqB}^\lor$ into $\mathsf{InqI}$ and $\mathsf{InqI}$ into
Downward-Closed Modal Team Logic $\mathsf{S4}\text{-}\mathsf{MT}_0$ (Sections 4.6–4.7)

Complete formalization of Sections 4.6 and 4.7 of Ciardelli, Iemhoff, and Yang
(*Questions and dependency in intuitionistic logic*, `arXiv:1704.01866v1`):

- **Section 4.6 (Negative resolution translation $\varphi \mapsto \varphi^n$)**:
  - Counterexample showing naive double negation $\neg\neg\varphi$ fails to embed
    $\mathsf{InqB}^\lor$ into $\mathsf{InqI}$: $\not\models_{\mathsf{InqB}^\lor} {?p}$ while
    $\models_{\mathsf{InqI}} \neg\neg{?p}$ (`not_classicalValid_polar_var`,
    `valid_neg_neg_polar_var`).
  - Generalized Glivenko theorem for validity:
    $\models_{\mathsf{InqB}^\lor} \varphi \iff \models_{\mathsf{InqI}} \varphi^n$
    (`classicalValid_iff_valid_negTrans`).
  - Full strong faithfulness for entailment:
    $\Phi \models_{\mathsf{InqB}^\lor} \psi \iff \Phi^n \models_{\mathsf{InqI}} \psi^n$
    (`classicalEntails_iff_entails_negTrans`).
- **Section 4.7 (Gödel $\mathsf{S4}$ translation $\varphi \mapsto \varphi^\Box$ into
  $\mathsf{S4}\text{-}\mathsf{MT}_0$)**:
  - Full syntax $\mathcal{L}_d$ of downward-closed modal team logic $\mathsf{MT}_0$
    (`Papers.arxiv_1704_01866.MT0Formula`), including propositional dependence atoms
    $\dep(p_1, \dots, p_n, q)$, conjunction $\land$, tensor disjunction $\lor$, intuitionistic
    implication $\to$, inquisitive disjunction $\lori$, and modalities $\Box, \Diamond$.
  - Modal Kripke models $(W, R, V)$, team successor relation $t R t'$, team semantics
    $M, t \models_{\mathsf{MT}_0} \varphi$ (`MT0Supports`), persistency, empty-team property,
    the $\Box$-upset characterization $M, t \models \Box\varphi \iff M, R[t] \models \varphi$,
    definability of dependence atoms via polar questions, and $\mathsf{S4}$ validity
    (`MT0S4Valid`).
  - Gödel $\mathsf{S4}$ translation $(\cdot)^\Box : \mathcal{L} \to \mathcal{L}_d$
    (`Formula.toMT0`) and cluster-quotient intuitionistic skeleton $\rho M$ of any preorder
    (reflexive-transitive) modal Kripke model $M$ (`S4ModalModel.skeleton`), proving the exact
    bridge $M, t \models_{\mathsf{S4}\text{-}\mathsf{MT}_0} \varphi^\Box \iff
    \rho M, t^c \models_{\mathsf{InqI}} \varphi$ (`mt0Supports_toMT0_iff_skeleton`) and the
    main embedding theorem $\models_{\mathsf{InqI}} \varphi \iff
    \models_{\mathsf{S4}\text{-}\mathsf{MT}_0} \varphi^\Box$ (`valid_iff_mt0S4Valid_toMT0`).

## Main declarations

- `Papers.arxiv_1704_01866.not_classicalValid_polar_var`,
  `Papers.arxiv_1704_01866.valid_neg_neg_polar_var`,
  `Papers.arxiv_1704_01866.classicalValid_iff_valid_negTrans`,
  `Papers.arxiv_1704_01866.classicalEntails_iff_entails_negTrans`: Section 4.6 negative resolution
  translation and generalized Glivenko theorems.
- `Papers.arxiv_1704_01866.MT0Formula`, `Papers.arxiv_1704_01866.ModalModel`,
  `Papers.arxiv_1704_01866.TeamSucc`, `Papers.arxiv_1704_01866.MT0Supports`,
  `Papers.arxiv_1704_01866.not_mt0Supports_anti_general_box`,
  `Papers.arxiv_1704_01866.not_mt0Supports_box_iff_relImage_general`,
  `Papers.arxiv_1704_01866.MT0Supports.anti_of_serial`,
  `Papers.arxiv_1704_01866.MT0Supports.anti_of_refl`, `Papers.arxiv_1704_01866.mt0Supports_empty`,
  `Papers.arxiv_1704_01866.mt0Supports_box_iff_relImage_of_serial`,
  `Papers.arxiv_1704_01866.mt0Supports_box_iff_relImage`,
  `Papers.arxiv_1704_01866.MT0Formula.depDef`, `Papers.arxiv_1704_01866.mt0Supports_depDef_iff`,
  `Papers.arxiv_1704_01866.S4ModalModel`, `Papers.arxiv_1704_01866.MT0S4Valid`,
  `Papers.arxiv_1704_01866.Formula.toMT0`, `Papers.arxiv_1704_01866.S4ModalModel.skeleton`,
  `Papers.arxiv_1704_01866.mt0Supports_toMT0_iff_skeleton`,
  `Papers.arxiv_1704_01866.valid_iff_mt0S4Valid_toMT0`: Section 4.7
  $\mathsf{S4}\text{-}\mathsf{MT}_0$ semantics and Gödel translation theorem.

## Source correspondence

Corresponds to `QDilL_arXiv.tex` (`arXiv:1704.01866v1`), Sections 4.6–4.7 (lines 1955–2103):
- Section 4.6 (lines 1955–1982): `not_classicalValid_polar_var`, `valid_neg_neg_polar_var`
  (line 1961), `classicalValid_iff_valid_negTrans` (Proposition 4.23),
  `classicalEntails_iff_entails_negTrans` (Proposition 4.24).
- Section 4.7 (lines 1985–2102): `MT0Formula` (Definition 4.25), `MT0Supports` (Definition 4.26),
  `MT0Formula.depDef`, `mt0Supports_depDef_iff` (footnote 10, line 2009),
  `not_mt0Supports_anti_general_box`, `MT0Supports.anti_of_serial`, `MT0Supports.anti_of_refl`,
  `mt0Supports_empty`, `not_mt0Supports_box_iff_relImage_general`,
  `mt0Supports_box_iff_relImage_of_serial`, `mt0Supports_box_iff_relImage` (lines 2018–2028),
  `Formula.toMT0` (Definition 4.27), `S4ModalModel.skeleton`, `mt0Supports_toMT0_iff_skeleton`,
  `valid_iff_mt0S4Valid_toMT0` (Theorem 4.28).

## Formalization notes

In `QDilL_arXiv.tex` (`arXiv:1704.01866v1`, Section 4.7, Definition 4.26 and lines 2006, 2014,
2021, 2027), the team $R$-successor relation $t R t'$ requires $t' \subseteq R[t]$ and
$\forall w \in t,\; R[w] \cap t' \neq \emptyset$, and $\Box\varphi$ is defined by universal
quantification over such $R$-successor teams $t'$. On arbitrary modal Kripke models $(W, R, V)$
where $R$ is not serial (contains a world with $R[w] = \emptyset$), a team containing a dead-end
world has no $R$-successor team and vacuously supports $\Box\bot$, whereas a subteam without
dead-end worlds need not support $\Box\bot$ (`not_mt0Supports_anti_general_box`), and
$M, t \models \Box\varphi$ does not coincide with $M, R[t] \models \varphi$
(`not_mt0Supports_box_iff_relImage_general`). Both persistency and the $R[t]$ characterization hold
sharply on all serial modal frames (`MT0Supports.anti_of_serial`,
`mt0Supports_box_iff_relImage_of_serial`), and in particular on all reflexive / $\mathsf{S4}$ modal
frames (`MT0Supports.anti_of_refl`, `mt0Supports_box_iff_relImage`), leaving Theorem 4.28
(`valid_iff_mt0S4Valid_toMT0`) completely unaffected. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

universe u v

namespace Papers.arxiv_1704_01866

/-! ### Section 4.6: Translation of $\mathsf{InqB}^\lor$ into $\mathsf{InqI}$ -/

section NegativeTranslation
variable {P : Type u}

/-- Naive double negation fails to embed $\mathsf{InqB}^\lor$ into $\mathsf{InqI}$: `?p` is not
classically valid in $\mathsf{InqB}^\lor$. -/
theorem not_classicalValid_polar_var (p : P) :
    ¬ ClassicalValid.{u, 0} (Formula.polar (.var p)) := by
  intro h
  let M : ClassicalModel.{u, 0} P := { World := Bool, val := fun b _ ↦ b }
  rcases classicalValid_iff.mp h M Set.univ with h1 | h2
  · exact Bool.false_ne_true (h1 false trivial)
  · have htr : ClassicalTruth M true (.var p) := by simp [M]
    exact (classicalSupports_neg_iff M Set.univ (.var p)).mp h2 true trivial htr

/-- Yet $\neg\neg{?p}$ is valid in $\mathsf{InqI}$. -/
theorem valid_neg_neg_polar_var (p : P) :
    Valid.{u, v} (Formula.polar (.var p)).neg.neg := by
  rw [valid_iff]
  intro M t s hst hs
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w hws
  have hneg_w : Truth M w (Formula.polar (.var p)).neg :=
    hs.anti (Set.singleton_subset_iff.mpr hws)
  -- Either w makes ¬p true (so w makes ?p true, contradiction), or some v ≥ w makes p true
  -- (so v makes ?p true, contradicting w ⊨ ¬?p).
  by_cases hnp : Truth M w (Formula.var p).neg
  · exact not_truth_and_neg (φ := Formula.polar (.var p)) (Or.inr hnp) hneg_w
  · rw [truth_iff, supports_neg] at hnp
    push Not at hnp
    rcases hnp with ⟨r, hr, hrp, hrne⟩
    exact hrne.ne_empty (hneg_w r hr (Or.inl hrp))

/-- Generalized Glivenko theorem for validity:
$\models_{\mathsf{InqB}^\lor} \varphi \iff \models_{\mathsf{InqI}} \varphi^n$. -/
theorem classicalValid_iff_valid_negTrans (φ : Formula P) :
    ClassicalValid.{u, u} φ ↔ Valid.{u, u} φ.negTrans := by
  have hcl_res : ClassicalValid.{u, u} φ ↔ ∃ α ∈ φ.resolutions, ClassicalValid.{u, u} α := by
    have hlist : ∀ (l : List (Formula P)), l ≠ [] →
        (ClassicalValid.{u, u} (Formula.bigLori l) ↔ ∃ α ∈ l, ClassicalValid.{u, u} α) := by
      intro l
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons a r ih =>
        intro _
        cases r with
        | nil => simp
        | cons b r' =>
          rw [Formula.bigLori_cons_cons]
          constructor
          · intro h
            rcases classical_split_property (Γ := (∅ : Set (Formula P)))
              (fun _ hx ↦ hx.elim) h with ha | hbr
            · exact ⟨a, List.mem_cons_self .., ha⟩
            · obtain ⟨α, hα, hv⟩ := (ih (List.cons_ne_nil b r')).mp hbr
              exact ⟨α, List.mem_cons_of_mem _ hα, hv⟩
          · rintro ⟨α, hα, hv⟩
            rcases List.mem_cons.mp hα with rfl | hα'
            · exact classicalValid_iff.mpr fun M t ↦ Or.inl (classicalValid_iff.mp hv M t)
            · exact classicalValid_iff.mpr fun M t ↦
                Or.inr (classicalValid_iff.mp ((ih (List.cons_ne_nil b r')).mpr ⟨α, hα', hv⟩) M t)
    calc ClassicalValid.{u, u} φ
        ↔ ClassicalValid.{u, u} (Formula.bigLori φ.resolutions) := by
          simp only [classicalValid_iff]
          exact forall₂_congr fun M t ↦ classicalEquiv_bigLori_resolutions φ M t
      _ ↔ ∃ α ∈ φ.resolutions, ClassicalValid.{u, u} α := hlist φ.resolutions φ.resolutions_ne_nil
  have hinq_res : Valid.{u, u} φ.negTrans ↔ ∃ α ∈ φ.resolutions, Valid.{u, u} α.neg.neg := by
    have hne : (φ.resolutions.map fun α ↦ α.neg.neg) ≠ [] := by simp [φ.resolutions_ne_nil]
    have hlist : ∀ (l : List (Formula P)), l ≠ [] →
        (Valid.{u, u} (Formula.bigLori l) ↔ ∃ β ∈ l, Valid.{u, u} β) := by
      intro l
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons a r ih =>
        intro _
        cases r with
        | nil => simp
        | cons b r' =>
          rw [Formula.bigLori_cons_cons]
          constructor
          · intro h
            rcases disjunction_property_lori h with ha | hbr
            · exact ⟨a, List.mem_cons_self .., ha⟩
            · obtain ⟨β, hβ, hv⟩ := (ih (List.cons_ne_nil b r')).mp hbr
              exact ⟨β, List.mem_cons_of_mem _ hβ, hv⟩
          · rintro ⟨β, hβ, hv⟩
            rcases List.mem_cons.mp hβ with rfl | hβ'
            · exact valid_iff.mpr fun M t ↦ Or.inl (valid_iff.mp hv M t)
            · exact valid_iff.mpr fun M t ↦
                Or.inr (valid_iff.mp ((ih (List.cons_ne_nil b r')).mpr ⟨β, hβ', hv⟩) M t)
    rw [Formula.negTrans_def, hlist _ hne]
    simp only [List.mem_map]
    exact ⟨fun ⟨_, ⟨α, hα, rfl⟩, hv⟩ ↦ ⟨α, hα, hv⟩,
      fun ⟨α, hα, hv⟩ ↦ ⟨α.neg.neg, ⟨α, hα, rfl⟩, hv⟩⟩
  rw [hcl_res, hinq_res]
  refine exists_congr fun α ↦ and_congr_right fun hα ↦ ?_
  have hstd : α.IsStandard := Formula.isStandard_of_mem_resolutions hα
  have hcl : ClassicalValid.{u, u} α ↔
      ClassicIntProvable (∅ : Set (IntFormula P)) α.toIntFormula := by
    rw [← cplEntails_iff_classicIntProvable, ← classicalEntails_ofIntFormula_iff_cpl.{u, u},
      Set.image_empty, Formula.ofIntFormula_toIntFormula hstd, classicalValid_def]
  have hipl : Valid.{u, u} α.neg.neg ↔
      IntProvable (∅ : Set (IntFormula P)) α.toIntFormula.neg.neg := by
    have hnn_eq : Formula.ofIntFormula α.toIntFormula.neg.neg = α.neg.neg := by
      simp [Formula.ofIntFormula_toIntFormula hstd]
    rw [← entails_ofIntFormula_iff_ipl ∅ α.toIntFormula.neg.neg, Set.image_empty, hnn_eq, valid_def]
  rw [hcl, hipl, ClassicIntProvable.iff_intProvable_neg_neg]

/-- Strong Glivenko faithfulness for entailment:
for any $\Phi \cup \{\psi\} \subseteq \mathcal{L}$,
$\Phi \models_{\mathsf{InqB}^\lor} \psi \iff \Phi^n \models_{\mathsf{InqI}} \psi^n$. -/
theorem classicalEntails_iff_entails_negTrans (Φ : Set (Formula P)) (ψ : Formula P) :
    ClassicalEntails.{u, u} Φ ψ ↔
      Entails.{u, u} (Formula.negTrans '' Φ) ψ.negTrans := by
  have hnegTrans_supports : ∀ (M : KripkeModel.{u, u} P) (t : Team M) (θ : Formula P),
      Supports M t θ.negTrans ↔ ∃ α ∈ θ.resolutions, Supports M t α.neg.neg := by
    intro M t θ
    rw [Formula.negTrans_def, supports_bigLori_iff M t (by simp [θ.resolutions_ne_nil])]
    simp only [List.mem_map]
    exact ⟨fun ⟨_, ⟨α, hα, rfl⟩, h⟩ ↦ ⟨α, hα, h⟩, fun ⟨α, hα, h⟩ ↦ ⟨α.neg.neg, ⟨α, hα, rfl⟩, h⟩⟩
  have hcl_res_supp : ∀ (M : ClassicalModel.{u, u} P) (t : ClassicalTeam M) (θ : Formula P),
      ClassicalSupports M t θ ↔ ∃ α ∈ θ.resolutions, ClassicalSupports M t α := by
    intro M t θ
    exact (classicalEquiv_bigLori_resolutions θ M t).trans
      (classicalSupports_bigLori_iff M t θ.resolutions_ne_nil)
  constructor
  · intro hcl M t ht
    by_contra hnotψ
    have hchoice : ∀ φ ∈ Φ, ∃ α ∈ φ.resolutions, Supports M t α.neg.neg := fun φ hφ ↦
      (hnegTrans_supports M t φ).mp (ht φ.negTrans ⟨φ, hφ, rfl⟩)
    let Γ_int : Set (IntFormula P) :=
      {γ | ∃ φ : Formula P, ∃ hφ : φ ∈ Φ, γ = (hchoice φ hφ).choose.toIntFormula}
    -- Show Γ_int ⊨_CPL β for some β ∈ R(ψ) using classical split + hcl!
    have hcl_Γ : ∃ β ∈ ψ.resolutions, CplEntails Γ_int β.toIntFormula := by
      -- Construct the classical model whose worlds are all valuations satisfying Γ_int
      let W : Type u := {w : P → Bool // ∀ γ ∈ Γ_int, γ.eval w = true}
      let Mc : ClassicalModel.{u, u} P := { World := W, val := fun w ↦ w.1 }
      have hMcΦ : ∀ φ ∈ Φ, ClassicalSupports Mc Set.univ φ := by
        intro φ hφ
        rw [hcl_res_supp]
        let α := (hchoice φ hφ).choose
        have hα_res : α ∈ φ.resolutions := (hchoice φ hφ).choose_spec.1
        have hα_std : α.IsStandard := Formula.isStandard_of_mem_resolutions hα_res
        refine ⟨α, hα_res, ?_⟩
        rw [hα_std.classicalIsTruthConditional Mc Set.univ]
        intro w _
        rw [classicalTruth_iff_eval_toIntFormula]
        exact w.2 α.toIntFormula ⟨φ, hφ, rfl⟩
      obtain ⟨β, hβ_res, hMcβ⟩ := (hcl_res_supp Mc Set.univ ψ).mp (hcl Mc Set.univ hMcΦ)
      refine ⟨β, hβ_res, fun w hw ↦ ?_⟩
      have hβ_std : β.IsStandard := Formula.isStandard_of_mem_resolutions hβ_res
      have htr : ClassicalTruth Mc ⟨w, hw⟩ β :=
        (hβ_std.classicalIsTruthConditional Mc Set.univ).mp hMcβ ⟨w, hw⟩ trivial
      rwa [classicalTruth_iff_eval_toIntFormula] at htr
    obtain ⟨β, hβ_res, hcpl⟩ := hcl_Γ
    have hcpc : ClassicIntProvable Γ_int β.toIntFormula :=
      (cplEntails_iff_classicIntProvable Γ_int β.toIntFormula).mp hcpl
    -- By compactness of ClassicIntProvable, extract a finite subset s ⊆ Γ_int
    obtain ⟨s, hs, hcpc_s⟩ := ClassicIntProvable.iff_exists_finset_subset.mp hcpc
    -- Convert `s ⊢_CPC β'` to `∅ ⊢_CPC (bigAnd s → β')`, apply Glivenko, and evaluate at M, t!
    have hnn_ent : ∀ (l : List (IntFormula P)) (δ : IntFormula P),
        ClassicIntProvable {x | x ∈ l} δ →
        (∀ x ∈ l, Supports M t (Formula.ofIntFormula x).neg.neg) →
        Supports M t (Formula.ofIntFormula δ).neg.neg := by
      intro l
      induction l with
      | nil =>
        intro δ hprov _
        have hprov' : ClassicIntProvable (∅ : Set (IntFormula P)) δ :=
          hprov.mono fun _ h ↦ by simp at h
        have hipc : IntProvable (∅ : Set (IntFormula P)) δ.neg.neg :=
          ClassicIntProvable.iff_intProvable_neg_neg.mp hprov'
        have hent : Entails.{u, u} (Formula.ofIntFormula '' (∅ : Set (IntFormula P)))
            (Formula.ofIntFormula δ.neg.neg) :=
          (entails_ofIntFormula_iff_ipl ∅ δ.neg.neg).mpr hipc
        rw [Set.image_empty] at hent
        exact hent M t fun _ h ↦ h.elim
      | cons a r ih =>
        intro δ hprov hsupp
        have hprov_imp : ClassicIntProvable {x | x ∈ r} (a.imp δ) := by
          rw [← ClassicIntProvable.insert_iff]
          exact hprov.mono fun x hx ↦ by simpa [Set.mem_insert_iff] using hx
        have himp_nn : Supports M t (Formula.ofIntFormula (a.imp δ)).neg.neg :=
          ih (a.imp δ) hprov_imp fun x hx ↦ hsupp x (List.mem_cons_of_mem _ hx)
        have ha_nn : Supports M t (Formula.ofIntFormula a).neg.neg :=
          hsupp a (List.mem_cons_self ..)
        -- In intuitionistic Kripke team semantics, `¬¬(a → δ)` and `¬¬a` entail `¬¬δ`!
        intro t' ht' hδneg
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro w hwt'
        have hw_imp : Truth M w (Formula.ofIntFormula (a.imp δ)).neg.neg :=
          (himp_nn.extend ht').anti (Set.singleton_subset_iff.mpr hwt')
        have hw_a : Truth M w (Formula.ofIntFormula a).neg.neg :=
          (ha_nn.extend ht').anti (Set.singleton_subset_iff.mpr hwt')
        have hw_d : Truth M w (Formula.ofIntFormula δ).neg :=
          hδneg.anti (Set.singleton_subset_iff.mpr hwt')
        -- By intuitionistic soundness on the standard formulas:
        -- `¬¬(a → δ) ∧ ¬¬a ∧ ¬δ ⊢_IPC ⊥`
        have hipc_bot :
            IntProvable {(a.imp δ).neg.neg, a.neg.neg, δ.neg} (.bot : IntFormula P) := by
          rw [IntProvable.iff_forall_eval_eq_top]
          intro H _ v hmod
          have h1 : (a.eval v ⇨ δ.eval v)ᶜᶜ = ⊤ := by
            simpa [IntFormula.eval_neg, IntFormula.eval_imp] using hmod _ (Or.inl rfl)
          have h2 : (a.eval v)ᶜᶜ = ⊤ := by
            simpa [IntFormula.eval_neg] using hmod _ (Or.inr (Or.inl rfl))
          have h3 : (δ.eval v)ᶜ = ⊤ := by
            simpa [IntFormula.eval_neg] using hmod _ (Or.inr (Or.inr rfl))
          have hle1 : (a.eval v ⇨ δ.eval v) ≤ (a.eval v)ᶜ := by
            rw [le_compl_iff_disjoint_right, disjoint_iff]
            have hδbot : δ.eval v ≤ ⊥ := by
              calc δ.eval v ≤ (δ.eval v)ᶜᶜ := le_compl_compl
                _ = (⊤ : H)ᶜ := by rw [h3]
                _ = ⊥ := compl_top
            exact le_bot_iff.mp (himp_inf_le.trans hδbot)
          have hle2 : (a.eval v)ᶜᶜ ≤ (a.eval v ⇨ δ.eval v)ᶜ := compl_le_compl hle1
          have htop : (a.eval v ⇨ δ.eval v)ᶜ = ⊤ := top_unique (h2 ▸ hle2)
          have hbot : (⊤ : H) = ⊥ := by
            calc (⊤ : H) = ((a.eval v ⇨ δ.eval v)ᶜ)ᶜ := h1.symm
              _ = (⊤ : H)ᶜ := by rw [htop]
              _ = ⊥ := compl_top
          exact hbot.symm
        have hent_bot : Entails.{u, u}
            (Formula.ofIntFormula '' {(a.imp δ).neg.neg, a.neg.neg, δ.neg})
            (Formula.ofIntFormula (.bot : IntFormula P)) :=
          (entails_ofIntFormula_iff_ipl _ _).mpr hipc_bot
        have hbot : Supports M {w} .bot := hent_bot M {w} fun θ hθ ↦ by
          rcases hθ with ⟨γ, hγ, rfl⟩
          rcases hγ with rfl | rfl | rfl
          · exact hw_imp
          · exact hw_a
          · exact hw_d
        exact Set.singleton_ne_empty w hbot
    have hβ_nn : Supports M t β.neg.neg := by
      have hstd_β : β.IsStandard := Formula.isStandard_of_mem_resolutions hβ_res
      rw [← Formula.ofIntFormula_toIntFormula hstd_β]
      refine hnn_ent s.toList β.toIntFormula ?_ ?_
      · exact hcpc_s.mono fun x hx ↦ Finset.mem_toList.mpr hx
      · intro x hx
        have hxΓ : x ∈ Γ_int := hs (Finset.mem_toList.mp hx)
        rcases hxΓ with ⟨φ, hφ, rfl⟩
        have hα_std : (hchoice φ hφ).choose.IsStandard :=
          Formula.isStandard_of_mem_resolutions (hchoice φ hφ).choose_spec.1
        rw [Formula.ofIntFormula_toIntFormula hα_std]
        exact (hchoice φ hφ).choose_spec.2
    exact hnotψ ((hnegTrans_supports M t ψ).mpr ⟨β, hβ_res, hβ_nn⟩)
  · intro hinq M t ht
    let t' : Team M.toKripkeModel := t
    have hnn_cl : ∀ (θ : Formula P),
        Supports M.toKripkeModel t' θ.negTrans ↔ ClassicalSupports M t θ := fun θ ↦ by
      rw [hnegTrans_supports M.toKripkeModel t' θ, hcl_res_supp]
      refine exists_congr fun α ↦ and_congr_right fun hα ↦ ?_
      rw [← classicalSupports_iff_supports_toKripkeModel M t α.neg.neg]
      exact ((classicalEquiv_neg_neg_iff_isTruthConditional α).mpr
        (Formula.isStandard_of_mem_resolutions hα).classicalIsTruthConditional M t).symm
    rw [← hnn_cl ψ]
    refine hinq M.toKripkeModel t' ?_
    rintro _ ⟨φ, hφ, rfl⟩
    exact (hnn_cl φ).mpr (ht φ hφ)

end NegativeTranslation

/-! ### Section 4.7: Translation of $\mathsf{InqI}$ into Downward-Closed Modal Team Logic
$\mathsf{S4}\text{-}\mathsf{MT}_0$ -/

section ModalTeamTranslation
variable {P : Type u}

/-- Language $\mathcal{L}_d$ of downward-closed modal team logic $\mathsf{MT}_0$. -/
inductive MT0Formula (P : Type u) : Type u where
  /-- Atomic proposition `p : P`. -/
  | var (p : P) : MT0Formula P
  /-- Falsum constant `⊥`. -/
  | bot : MT0Formula P
  /-- Propositional dependence atom $\dep(p_1, \dots, p_n, q)$. -/
  | dep (ps : List P) (q : P) : MT0Formula P
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : MT0Formula P) : MT0Formula P
  /-- Tensor disjunction $\varphi \lor \psi$. -/
  | lor (φ ψ : MT0Formula P) : MT0Formula P
  /-- Intuitionistic implication $\varphi \to \psi$. -/
  | imp (φ ψ : MT0Formula P) : MT0Formula P
  /-- Inquisitive disjunction $\varphi \lori \psi$. -/
  | lori (φ ψ : MT0Formula P) : MT0Formula P
  /-- Box modality $\Box\varphi$. -/
  | box (φ : MT0Formula P) : MT0Formula P
  /-- Diamond modality $\Diamond\varphi$. -/
  | diamond (φ : MT0Formula P) : MT0Formula P
  deriving DecidableEq

/-- A modal Kripke model $M = \langle W, R, V \rangle$ for $\mathsf{MT}_0$. -/
structure ModalModel (P : Type u) : Type (max u (v + 1)) where
  /-- Set of possible worlds $W$. -/
  World : Type v
  /-- Accessibility relation $R \subseteq W \times W$. -/
  rel : World → World → Prop
  /-- Classical atomic valuation $V : W \to P \to \mathrm{Bool}$. -/
  val : World → P → Bool

/-- A team in a modal Kripke model `M` is a set of worlds `t : Set M.World`. -/
abbrev ModalTeam (M : ModalModel.{u, v} P) : Type v := Set M.World

/-- Relational image $R[t] = \{v \in W \mid \exists w \in t,\; w R v\}$ in a modal model `M`. -/
def modalRelImage (M : ModalModel.{u, v} P) (t : ModalTeam M) : ModalTeam M :=
  {v : M.World | ∃ w ∈ t, M.rel w v}

@[simp, grind =] lemma mem_modalRelImage_iff {M : ModalModel.{u, v} P} {t : ModalTeam M}
    {v : M.World} : v ∈ modalRelImage M t ↔ ∃ w ∈ t, M.rel w v := Iff.rfl

/-- Team $R$-successor relation $t R t'$:
$t' \subseteq R[t]$ and for all $w \in t$, $R[w] \cap t' \neq \emptyset$. -/
def TeamSucc (M : ModalModel.{u, v} P) (t t' : ModalTeam M) : Prop :=
  t' ⊆ modalRelImage M t ∧ ∀ w ∈ t, ∃ v ∈ t', M.rel w v

lemma teamSucc_def (M : ModalModel.{u, v} P) (t t' : ModalTeam M) :
    TeamSucc M t t' = (t' ⊆ modalRelImage M t ∧ ∀ w ∈ t, ∃ v ∈ t', M.rel w v) := rfl

@[grind =] lemma teamSucc_iff {M : ModalModel.{u, v} P} {t t' : ModalTeam M} :
    TeamSucc M t t' ↔ t' ⊆ modalRelImage M t ∧ ∀ w ∈ t, ∃ v ∈ t', M.rel w v := Iff.rfl

/-- Team semantics $M, t \models_{\mathsf{MT}_0} \varphi$ for downward-closed modal team logic. -/
def MT0Supports (M : ModalModel.{u, v} P) (t : ModalTeam M) : MT0Formula P → Prop
  | .var p => ∀ w ∈ t, M.val w p = true
  | .bot => t = ∅
  | .dep ps q => ∀ w ∈ t, ∀ w' ∈ t, (∀ p ∈ ps, M.val w p = M.val w' p) → M.val w q = M.val w' q
  | .and φ ψ => MT0Supports M t φ ∧ MT0Supports M t ψ
  | .lor φ ψ => ∃ t₁ t₂ : ModalTeam M, t = t₁ ∪ t₂ ∧ MT0Supports M t₁ φ ∧ MT0Supports M t₂ ψ
  | .imp φ ψ => ∀ t' : ModalTeam M, t' ⊆ t → MT0Supports M t' φ → MT0Supports M t' ψ
  | .lori φ ψ => MT0Supports M t φ ∨ MT0Supports M t ψ
  | .box φ => ∀ t' : ModalTeam M, TeamSucc M t t' → MT0Supports M t' φ
  | .diamond φ => ∃ t' : ModalTeam M, TeamSucc M t t' ∧ MT0Supports M t' φ

@[simp, grind =] lemma mt0Supports_var (M : ModalModel.{u, v} P) (t : ModalTeam M) (p : P) :
    MT0Supports M t (.var p) ↔ ∀ w ∈ t, M.val w p = true := Iff.rfl
@[simp, grind =] lemma mt0Supports_bot (M : ModalModel.{u, v} P) (t : ModalTeam M) :
    MT0Supports M t .bot ↔ t = ∅ := Iff.rfl
@[simp, grind =] lemma mt0Supports_dep (M : ModalModel.{u, v} P) (t : ModalTeam M)
    (ps : List P) (q : P) :
    MT0Supports M t (.dep ps q) ↔
      ∀ w ∈ t, ∀ w' ∈ t, (∀ p ∈ ps, M.val w p = M.val w' p) → M.val w q = M.val w' q := Iff.rfl
@[simp, grind =] lemma mt0Supports_and (M : ModalModel.{u, v} P) (t : ModalTeam M)
    (φ ψ : MT0Formula P) :
    MT0Supports M t (.and φ ψ) ↔ MT0Supports M t φ ∧ MT0Supports M t ψ := Iff.rfl
@[simp, grind =] lemma mt0Supports_lor (M : ModalModel.{u, v} P) (t : ModalTeam M)
    (φ ψ : MT0Formula P) :
    MT0Supports M t (.lor φ ψ) ↔
      ∃ t₁ t₂ : ModalTeam M, t = t₁ ∪ t₂ ∧ MT0Supports M t₁ φ ∧ MT0Supports M t₂ ψ := Iff.rfl
@[simp, grind =] lemma mt0Supports_imp (M : ModalModel.{u, v} P) (t : ModalTeam M)
    (φ ψ : MT0Formula P) :
    MT0Supports M t (.imp φ ψ) ↔
      ∀ t' : ModalTeam M, t' ⊆ t → MT0Supports M t' φ → MT0Supports M t' ψ := Iff.rfl
@[simp, grind =] lemma mt0Supports_lori (M : ModalModel.{u, v} P) (t : ModalTeam M)
    (φ ψ : MT0Formula P) :
    MT0Supports M t (.lori φ ψ) ↔ MT0Supports M t φ ∨ MT0Supports M t ψ := Iff.rfl
@[simp, grind =] lemma mt0Supports_box (M : ModalModel.{u, v} P) (t : ModalTeam M)
    (φ : MT0Formula P) :
    MT0Supports M t (.box φ) ↔ ∀ t' : ModalTeam M, TeamSucc M t t' → MT0Supports M t' φ := Iff.rfl
@[simp, grind =] lemma mt0Supports_diamond (M : ModalModel.{u, v} P) (t : ModalTeam M)
    (φ : MT0Formula P) :
    MT0Supports M t (.diamond φ) ↔ ∃ t' : ModalTeam M, TeamSucc M t t' ∧ MT0Supports M t' φ :=
  Iff.rfl

/-- Counterexample to downward persistency on non-serial modal frames under the `TeamSucc` clause
for $\Box$: when $M = (\{0, 1\}, \{(0, 0)\}, V)$, world $1$ has no $R$-successor, so $t = \{0, 1\}$
has no team successor and vacuously supports $\Box\bot$, whereas its subteam $s = \{0\} \subseteq t$
has team successor $\{0\}$ and does not support $\Box\bot$. -/
theorem not_mt0Supports_anti_general_box :
    ∃ (M : ModalModel.{u, 0} P) (s t : ModalTeam M) (φ : MT0Formula P),
      s ⊆ t ∧ MT0Supports M t φ ∧ ¬ MT0Supports M s φ := by
  let M : ModalModel.{u, 0} P := {
    World := Bool
    rel := fun w v ↦ w = false ∧ v = false
    val := fun _ _ ↦ false
  }
  refine ⟨M, {false}, Set.univ, .box .bot, Set.subset_univ _, ?_, ?_⟩
  · intro t' ⟨_, htot⟩
    obtain ⟨v, _, hrel⟩ := htot true trivial
    exact (Bool.false_ne_true hrel.1.symm).elim
  · intro h
    have hsucc : TeamSucc M {false} {false} :=
      ⟨fun v hv ↦ ⟨false, rfl, rfl, hv⟩, fun w hw ↦ ⟨false, rfl, hw, rfl⟩⟩
    exact Set.singleton_ne_empty false (h {false} hsucc)

/-- Persistency (downward closure) of $\mathsf{MT}_0$ under the seriality assumption
$\forall w,\; \exists v,\; w R v$ (in particular, on all reflexive / $\mathsf{S4}$ modal frames):
if $M, t \models_{\mathsf{MT}_0} \varphi$ and $s \subseteq t$, then
$M, s \models_{\mathsf{MT}_0} \varphi$. -/
theorem MT0Supports.anti_of_serial {M : ModalModel.{u, v} P}
    (hser : ∀ w : M.World, ∃ v : M.World, M.rel w v)
    {φ : MT0Formula P} {s t : ModalTeam M} (h : MT0Supports M t φ) (hst : s ⊆ t) :
    MT0Supports M s φ := by
  classical
  induction φ generalizing s t with
  | var _ => exact fun w hw ↦ h w (hst hw)
  | bot => exact Set.subset_empty_iff.mp (h ▸ hst)
  | dep _ _ => exact fun w hw w' hw' ↦ h w (hst hw) w' (hst hw')
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hst, ih₂ h.2 hst⟩
  | lor _ _ ih₁ ih₂ =>
    rcases h with ⟨t₁, t₂, rfl, h₁, h₂⟩
    refine ⟨s ∩ t₁, s ∩ t₂, ?_, ih₁ h₁ Set.inter_subset_right, ih₂ h₂ Set.inter_subset_right⟩
    rw [← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hst]
  | imp _ _ _ _ => exact fun r hrs hr ↦ h r (hrs.trans hst) hr
  | lori _ _ ih₁ ih₂ => exact h.elim (fun h₁ ↦ Or.inl (ih₁ h₁ hst)) (fun h₂ ↦ Or.inr (ih₂ h₂ hst))
  | box ψ ih =>
    intro s' ⟨hs'_img, hs'_tot⟩
    let t' : ModalTeam M := s' ∪ {v | ∃ w ∈ t \ s, v = (hser w).choose}
    have ht'_succ : TeamSucc M t t' := by
      refine ⟨?_, fun w hwt ↦ ?_⟩
      · rintro v (hv | ⟨w, ⟨hwt, _⟩, rfl⟩)
        · obtain ⟨w, hws, hwv⟩ := hs'_img hv
          exact ⟨w, hst hws, hwv⟩
        · exact ⟨w, hwt, (hser w).choose_spec⟩
      · by_cases hws : w ∈ s
        · obtain ⟨v, hvs', hwv⟩ := hs'_tot w hws
          exact ⟨v, Or.inl hvs', hwv⟩
        · exact ⟨(hser w).choose, Or.inr ⟨w, ⟨hwt, hws⟩, rfl⟩, (hser w).choose_spec⟩
    exact ih (h t' ht'_succ) Set.subset_union_left
  | diamond ψ ih =>
    rcases h with ⟨t', ⟨ht'_img, ht'_tot⟩, hψ⟩
    refine ⟨t' ∩ modalRelImage M s, ⟨Set.inter_subset_right, fun w hws ↦ ?_⟩,
      ih hψ Set.inter_subset_left⟩
    obtain ⟨v, hvt', hwv⟩ := ht'_tot w (hst hws)
    exact ⟨v, ⟨hvt', w, hws, hwv⟩, hwv⟩

/-- On reflexive (in particular $\mathsf{S4}$) modal frames, `MT0Supports` is downward closed
for all formulas including $\Box$. -/
theorem MT0Supports.anti_of_refl {M : ModalModel.{u, v} P} (hrefl : ∀ w : M.World, M.rel w w)
    {φ : MT0Formula P} {s t : ModalTeam M} (h : MT0Supports M t φ) (hst : s ⊆ t) :
    MT0Supports M s φ :=
  h.anti_of_serial (fun w ↦ ⟨w, hrefl w⟩) hst

/-- Empty team property for $\mathsf{MT}_0$: $M, \emptyset \models_{\mathsf{MT}_0} \varphi$ for
every modal model `M` and formula $\varphi \in \mathcal{L}_d$. -/
@[simp] theorem mt0Supports_empty (M : ModalModel.{u, v} P) (φ : MT0Formula P) :
    MT0Supports M ∅ φ := by
  induction φ with
  | var _ | dep _ _ => simp
  | bot => rfl
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | lor _ _ ih₁ ih₂ => exact ⟨∅, ∅, (Set.union_empty ∅).symm, ih₁, ih₂⟩
  | imp _ _ _ ih₂ => exact fun _ hs _ ↦ (Set.subset_empty_iff.mp hs).symm ▸ ih₂
  | lori _ _ ih₁ _ => exact Or.inl ih₁
  | box _ ih =>
    intro t' ⟨ht'_img, _⟩
    have hempty : t' = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      obtain ⟨_, hw, _⟩ := ht'_img hv; exact hw
    exact hempty ▸ ih
  | diamond _ ih =>
    exact ⟨∅, ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩, ih⟩

/-- Counterexample to the unrestricted equivalence $M, t \models_{\mathsf{MT}_0} \Box\varphi \iff
M, R[t] \models_{\mathsf{MT}_0} \varphi$ on non-serial modal frames: when $M = (\{0, 1\},
\{(0, 0)\}, V)$ and $t = \{0, 1\}$, world $1$ has no $R$-successor so $t$ vacuously supports
$\Box\bot$, whereas $R[t] = \{0\} \neq \emptyset$ does not support $\bot$. -/
theorem not_mt0Supports_box_iff_relImage_general :
    ∃ (M : ModalModel.{u, 0} P) (t : ModalTeam M) (φ : MT0Formula P),
      ¬ (MT0Supports M t (.box φ) ↔ MT0Supports M (modalRelImage M t) φ) := by
  let M : ModalModel.{u, 0} P := {
    World := Bool
    rel := fun w v ↦ w = false ∧ v = false
    val := fun _ _ ↦ false
  }
  refine ⟨M, Set.univ, .bot, fun hiff ↦ ?_⟩
  have hbox : MT0Supports M Set.univ (.box .bot) := by
    intro t' ⟨_, htot⟩
    obtain ⟨_, _, hrel⟩ := htot true trivial
    exact (Bool.false_ne_true hrel.1.symm).elim
  have himg : modalRelImage M Set.univ = ∅ := hiff.mp hbox
  have hmem : (false : M.World) ∈ modalRelImage M Set.univ := ⟨false, trivial, rfl, rfl⟩
  rw [himg] at hmem
  exact hmem

/-- Sharp repair on serial modal models: whenever every world has at least one $R$-successor,
$M, t \models_{\mathsf{MT}_0} \Box\varphi \iff M, R[t] \models_{\mathsf{MT}_0} \varphi$. -/
theorem mt0Supports_box_iff_relImage_of_serial {M : ModalModel.{u, v} P}
    (hser : ∀ w : M.World, ∃ v : M.World, M.rel w v)
    (t : ModalTeam M) (φ : MT0Formula P) :
    MT0Supports M t (.box φ) ↔ MT0Supports M (modalRelImage M t) φ := by
  constructor
  · intro h
    refine h (modalRelImage M t) ⟨Set.Subset.rfl, fun w hwt ↦ ?_⟩
    obtain ⟨v, hwv⟩ := hser w
    exact ⟨v, ⟨w, hwt, hwv⟩, hwv⟩
  · intro h t' ⟨ht'_img, _⟩
    exact h.anti_of_serial hser ht'_img

/-- On any reflexive (in particular $\mathsf{S4}$) modal model `M`, the $\Box$ clause simplifies to
$M, t \models_{\mathsf{MT}_0} \Box\varphi \iff M, R[t] \models_{\mathsf{MT}_0} \varphi$. -/
theorem mt0Supports_box_iff_relImage {M : ModalModel.{u, v} P} (hrefl : ∀ w : M.World, M.rel w w)
    (t : ModalTeam M) (φ : MT0Formula P) :
    MT0Supports M t (.box φ) ↔ MT0Supports M (modalRelImage M t) φ :=
  mt0Supports_box_iff_relImage_of_serial (fun w ↦ ⟨w, hrefl w⟩) t φ

/-- Syntactic negation $\neg\varphi := \varphi \to \bot$ in $\mathcal{L}_d$. -/
def MT0Formula.neg (φ : MT0Formula P) : MT0Formula P := .imp φ .bot

lemma MT0Formula.neg_def (φ : MT0Formula P) : φ.neg = .imp φ .bot := rfl

/-- Polar question abbreviation $?p := p \lori \neg p$ in $\mathcal{L}_d$. -/
def MT0Formula.polarVar (p : P) : MT0Formula P := .lori (.var p) (.neg (.var p))

lemma MT0Formula.polarVar_def (p : P) :
    MT0Formula.polarVar p = .lori (.var p) (.neg (.var p)) := rfl

/-- Conjunction of polar questions ${?p_1} \land \dots \land {?p_n}$ in $\mathcal{L}_d$. -/
def MT0Formula.polarConj : List P → MT0Formula P
  | [] => .imp .bot .bot
  | [p] => .polarVar p
  | p :: p' :: ps => .and (.polarVar p) (.polarConj (p' :: ps))

@[simp, grind =] lemma MT0Formula.polarConj_nil :
    (MT0Formula.polarConj ([] : List P)) = .imp .bot .bot := rfl
@[simp, grind =] lemma MT0Formula.polarConj_singleton (p : P) :
    MT0Formula.polarConj [p] = .polarVar p := rfl
@[simp, grind =] lemma MT0Formula.polarConj_cons_cons (p p' : P) (ps : List P) :
    MT0Formula.polarConj (p :: p' :: ps) = .and (.polarVar p) (.polarConj (p' :: ps)) := rfl

/-- Polar-question definition ${?p_1} \land \dots \land {?p_n} \to {?q}$ of the dependence atom
$\dep(p_1, \dots, p_n, q)$ in $\mathsf{MT}_0$. -/
def MT0Formula.depDef (ps : List P) (q : P) : MT0Formula P :=
  .imp (.polarConj ps) (.polarVar q)

lemma MT0Formula.depDef_def (ps : List P) (q : P) :
    MT0Formula.depDef ps q = .imp (.polarConj ps) (.polarVar q) := rfl

private theorem mt0Supports_polarVar_iff (M : ModalModel.{u, v} P) (t : ModalTeam M) (p : P) :
    MT0Supports M t (.polarVar p) ↔ ∀ w ∈ t, ∀ w' ∈ t, M.val w p = M.val w' p := by
  simp only [MT0Formula.polarVar, MT0Formula.neg, mt0Supports_lori, mt0Supports_var,
    mt0Supports_imp, mt0Supports_bot]
  constructor
  · rintro (htrue | hfalse) w hw w' hw'
    · rw [htrue w hw, htrue w' hw']
    · have hf : ∀ u ∈ t, M.val u p = false := fun u hu ↦ by
        cases hvu : M.val u p
        · rfl
        · exact False.elim (Set.singleton_ne_empty u
            (hfalse {u} (Set.singleton_subset_iff.mpr hu) fun x hx ↦
              (Set.mem_singleton_iff.mp hx) ▸ hvu))
      rw [hf w hw, hf w' hw']
  · intro hconst
    by_cases hempty : t = ∅
    · subst hempty; exact Or.inl fun _ h ↦ h.elim
    · obtain ⟨w₀, hw₀⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      cases hv₀ : M.val w₀ p
      · refine Or.inr fun s hs hsp ↦ Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_
        have hup : M.val u p = true := hsp u hu
        have hu₀ : M.val u p = false := (hconst u (hs hu) w₀ hw₀).trans hv₀
        exact Bool.false_ne_true (hu₀.symm.trans hup)
      · exact Or.inl fun u hu ↦ (hconst u hu w₀ hw₀).trans hv₀

private theorem mt0Supports_polarConj_iff (M : ModalModel.{u, v} P) (t : ModalTeam M)
    (ps : List P) :
    MT0Supports M t (.polarConj ps) ↔
      ∀ p ∈ ps, ∀ w ∈ t, ∀ w' ∈ t, M.val w p = M.val w' p := by
  induction ps with
  | nil => simp [MT0Formula.polarConj]
  | cons p r ih =>
    cases r with
    | nil => simp [MT0Formula.polarConj, mt0Supports_polarVar_iff]
    | cons p' r' =>
      simp only [MT0Formula.polarConj, mt0Supports_and, mt0Supports_polarVar_iff, ih,
        List.mem_cons, forall_eq_or_imp]

/-- Definability of dependence atoms in $\mathsf{MT}_0$: on every modal Kripke model `M` and team
`t`, $M, t \models_{\mathsf{MT}_0} \dep(p_1, \dots, p_n, q)$ iff
$M, t \models_{\mathsf{MT}_0} {?p_1} \land \dots \land {?p_n} \to {?q}$. -/
theorem mt0Supports_depDef_iff (M : ModalModel.{u, v} P) (t : ModalTeam M)
    (ps : List P) (q : P) :
    MT0Supports M t (.depDef ps q) ↔ MT0Supports M t (.dep ps q) := by
  simp only [MT0Formula.depDef, mt0Supports_imp, mt0Supports_polarConj_iff,
    mt0Supports_polarVar_iff, mt0Supports_dep]
  constructor
  · intro h w hw w' hw' heq
    refine h ({w, w'} : ModalTeam M) (fun u hu ↦ ?_) (fun p hp u hu v hv ↦ ?_) w (Or.inl rfl)
      w' (Or.inr rfl)
    · rcases hu with rfl | rfl <;> assumption
    · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rfl
      · exact heq p hp
      · exact (heq p hp).symm
      · rfl
  · intro h s hs hps w hw w' hw'
    exact h w (hs hw) w' (hs hw') fun p hp ↦ hps p hp w hw w' hw'

/-- An $\mathsf{S4}$-modal Kripke model: a `ModalModel P` whose accessibility relation $R$ is
reflexive and transitive. -/
structure S4ModalModel (P : Type u) extends ModalModel.{u, v} P where
  /-- Reflexivity of $R$. -/
  rel_refl : ∀ w : World, rel w w
  /-- Transitivity of $R$. -/
  rel_trans : ∀ ⦃a b c : World⦄, rel a b → rel b c → rel a c

/-- Semantic validity $\models_{\mathsf{S4}\text{-}\mathsf{MT}_0} \varphi$ across all
$\mathsf{S4}$-modal Kripke models at universe `v`. -/
def MT0S4Valid (φ : MT0Formula P) : Prop :=
  ∀ (M : S4ModalModel.{u, v} P) (t : ModalTeam M.toModalModel),
    MT0Supports M.toModalModel t φ

lemma mt0S4Valid_def (φ : MT0Formula P) :
    MT0S4Valid.{u, v} φ =
      ∀ (M : S4ModalModel.{u, v} P) (t : ModalTeam M.toModalModel),
        MT0Supports M.toModalModel t φ := rfl

@[grind =] lemma mt0S4Valid_iff {φ : MT0Formula P} :
    MT0S4Valid.{u, v} φ ↔
      ∀ (M : S4ModalModel.{u, v} P) (t : ModalTeam M.toModalModel),
        MT0Supports M.toModalModel t φ := Iff.rfl

/-- Gödel $\mathsf{S4}$ translation $(\cdot)^\Box : \mathcal{L} \to \mathcal{L}_d$. -/
def Formula.toMT0 : Formula P → MT0Formula P
  | .var p => .box (.var p)
  | .bot => .box .bot
  | .and φ ψ => .and φ.toMT0 ψ.toMT0
  | .lor φ ψ => .lor φ.toMT0 ψ.toMT0
  | .lori φ ψ => .lori φ.toMT0 ψ.toMT0
  | .imp φ ψ => .box (.imp φ.toMT0 ψ.toMT0)

@[simp, grind =] lemma Formula.toMT0_var (p : P) : (Formula.var p).toMT0 = .box (.var p) := rfl
@[simp, grind =] lemma Formula.toMT0_bot : (Formula.bot : Formula P).toMT0 = .box .bot := rfl
@[simp, grind =] lemma Formula.toMT0_and (φ ψ : Formula P) :
    (Formula.and φ ψ).toMT0 = .and φ.toMT0 ψ.toMT0 := rfl
@[simp, grind =] lemma Formula.toMT0_lor (φ ψ : Formula P) :
    (Formula.lor φ ψ).toMT0 = .lor φ.toMT0 ψ.toMT0 := rfl
@[simp, grind =] lemma Formula.toMT0_lori (φ ψ : Formula P) :
    (Formula.lori φ ψ).toMT0 = .lori φ.toMT0 ψ.toMT0 := rfl
@[simp, grind =] lemma Formula.toMT0_imp (φ ψ : Formula P) :
    (Formula.imp φ ψ).toMT0 = .box (.imp φ.toMT0 ψ.toMT0) := rfl

/-- Cluster equivalence relation on an $\mathsf{S4}$-modal model:
$w \sim v \iff w R v \land v R w$. -/
def S4ModalModel.clusterSetoid (M : S4ModalModel.{u, v} P) : Setoid M.World where
  r w v := M.rel w v ∧ M.rel v w
  iseqv := {
    refl := fun w ↦ ⟨M.rel_refl w, M.rel_refl w⟩
    symm := fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩
    trans := fun ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ ↦ ⟨M.rel_trans h₁ h₃, M.rel_trans h₄ h₂⟩
  }

/-- Cluster quotient $\rho W = W / {\sim}$ of an $\mathsf{S4}$-modal model. -/
abbrev S4ModalModel.Cluster (M : S4ModalModel.{u, v} P) : Type v :=
  Quotient M.clusterSetoid

/-- Partial order on clusters of an $\mathsf{S4}$-modal model: $w^c \le v^c \iff w R v$. -/
@[instance_reducible]
def S4ModalModel.instPartialOrderCluster (M : S4ModalModel.{u, v} P) :
    PartialOrder M.Cluster where
  le := Quotient.lift₂ M.rel fun _ _ _ _ ⟨h12, h21⟩ ⟨h34, h43⟩ ↦
    propext ⟨fun h ↦ M.rel_trans h21 (M.rel_trans h h34),
      fun h ↦ M.rel_trans h12 (M.rel_trans h h43)⟩
  le_refl := fun q ↦ Quotient.inductionOn q fun w ↦ M.rel_refl w
  le_trans := fun a b c ↦ Quotient.inductionOn₃ a b c fun _ _ _ h₁ h₂ ↦ M.rel_trans h₁ h₂
  le_antisymm := fun a b ↦ Quotient.inductionOn₂ a b fun _ _ h₁ h₂ ↦
    Quotient.sound (s := M.clusterSetoid) ⟨h₁, h₂⟩

attribute [local instance] S4ModalModel.instPartialOrderCluster

/-- Intuitionistic Kripke skeleton $\rho M = \langle \rho W, \rho R, \rho V \rangle$ of an
$\mathsf{S4}$-modal model `M`. -/
def S4ModalModel.skeleton (M : S4ModalModel.{u, v} P) : KripkeModel.{u, v} P where
  World := M.Cluster
  instPartialOrder := M.instPartialOrderCluster
  val := fun p ↦ ⟨{q | Quotient.lift (fun w ↦ ∀ u, M.rel w u → M.val u p = true)
      (fun _ _ (h : M.rel _ _ ∧ M.rel _ _) ↦ propext ⟨fun h' u hvu ↦ h' u (M.rel_trans h.1 hvu),
        fun h' u hwu ↦ h' u (M.rel_trans h.2 hwu)⟩) q}, by
    intro q₁ q₂ hle hq₁
    refine Quotient.inductionOn₂ q₁ q₂ (fun w₁ w₂ hle' hq₁' ↦ ?_) hle hq₁
    intro u hw₂u
    exact hq₁' u (M.rel_trans hle' hw₂u)⟩

/-- Cluster projection $w \mapsto w^c$ into the skeleton model `M.skeleton`. -/
def S4ModalModel.toCluster (M : S4ModalModel.{u, v} P) (w : M.World) : M.skeleton.World :=
  Quotient.mk M.clusterSetoid w

/-- Order on clusters in `M.skeleton`: $w^c \le v^c \iff w R v$. -/
theorem S4ModalModel.toCluster_le_iff (M : S4ModalModel.{u, v} P) (w v : M.World) :
    M.toCluster w ≤ M.toCluster v ↔ M.rel w v := Iff.rfl

/-- Atomic valuation on `M.skeleton`:
$w^c \in (\rho V)(p) \iff \forall u,\; w R u \to V(u, p) = 1$. -/
theorem S4ModalModel.toCluster_mem_skeleton_val_iff (M : S4ModalModel.{u, v} P)
    (w : M.World) (p : P) :
    M.toCluster w ∈ M.skeleton.val p ↔ ∀ u, M.rel w u → M.val u p = true := Iff.rfl

/-- Upward closure of the cluster image $t^c$ equals the cluster image of $R[t]$. -/
theorem S4ModalModel.upwardClosure_toCluster_image (M : S4ModalModel.{u, v} P)
    (t : ModalTeam M.toModalModel) :
    upwardClosure M.skeleton (M.toCluster '' t) =
      M.toCluster '' modalRelImage M.toModalModel t := by
  ext q
  refine Quotient.inductionOn q fun v ↦ ?_
  constructor
  · rintro ⟨_, ⟨w, hwt, rfl⟩, hle⟩
    exact ⟨v, ⟨w, hwt, hle⟩, rfl⟩
  · rintro ⟨u, ⟨w, hwt, hwu⟩, huv⟩
    have huv' : M.rel u v ∧ M.rel v u := Quotient.exact huv
    exact ⟨M.toCluster w, ⟨w, hwt, rfl⟩, M.rel_trans hwu huv'.1⟩

/-- Key bridge lemma:
for any $\mathsf{S4}$-modal Kripke model `M`, team `t`, and formula $\varphi \in \mathcal{L}$,
$M, t \models_{\mathsf{S4}\text{-}\mathsf{MT}_0} \varphi^\Box \iff
\rho M, t^c \models_{\mathsf{InqI}} \varphi$. -/
theorem mt0Supports_toMT0_iff_skeleton (M : S4ModalModel.{u, v} P)
    (t : ModalTeam M.toModalModel) (φ : Formula P) :
    MT0Supports M.toModalModel t φ.toMT0 ↔
      Supports M.skeleton (M.toCluster '' t) φ := by
  induction φ generalizing t with
  | var p =>
    rw [Formula.toMT0_var, mt0Supports_box_iff_relImage M.rel_refl, mt0Supports_var, supports_var]
    constructor
    · rintro h _ ⟨w, hwt, rfl⟩
      rw [S4ModalModel.toCluster_mem_skeleton_val_iff]
      intro u hwu
      exact h u ⟨w, hwt, hwu⟩
    · rintro h u ⟨w, hwt, hwu⟩
      exact (S4ModalModel.toCluster_mem_skeleton_val_iff M w p).mp
        (h (M.toCluster w) ⟨w, hwt, rfl⟩) u hwu
  | bot =>
    rw [Formula.toMT0_bot, mt0Supports_box_iff_relImage M.rel_refl, mt0Supports_bot, supports_bot,
      Set.image_eq_empty]
    constructor
    · intro h
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hwt
      have : w ∈ modalRelImage M.toModalModel t := ⟨w, hwt, M.rel_refl w⟩
      rw [h] at this; exact this
    · intro h; subst h; ext v; simp
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ t) (ih₂ t)
  | lori _ _ ih₁ ih₂ => exact or_congr (ih₁ t) (ih₂ t)
  | lor ψ χ ih₁ ih₂ =>
    rw [Formula.toMT0_lor, mt0Supports_lor, supports_lor]
    constructor
    · rintro ⟨t₁, t₂, rfl, h₁, h₂⟩
      exact ⟨M.toCluster '' t₁, M.toCluster '' t₂, Set.image_union _ t₁ t₂,
        (ih₁ t₁).mp h₁, (ih₂ t₂).mp h₂⟩
    · rintro ⟨q₁, q₂, heq, h₁, h₂⟩
      let t₁ : ModalTeam M.toModalModel := t ∩ M.toCluster ⁻¹' q₁
      let t₂ : ModalTeam M.toModalModel := t ∩ M.toCluster ⁻¹' q₂
      have ht₁_img : M.toCluster '' t₁ = q₁ := by
        rw [Set.image_inter_preimage, Set.inter_eq_right.mpr (heq ▸ Set.subset_union_left)]
      have ht₂_img : M.toCluster '' t₂ = q₂ := by
        rw [Set.image_inter_preimage, Set.inter_eq_right.mpr (heq ▸ Set.subset_union_right)]
      refine ⟨t₁, t₂, ?_, (ih₁ t₁).mpr (ht₁_img.symm ▸ h₁), (ih₂ t₂).mpr (ht₂_img.symm ▸ h₂)⟩
      ext w
      constructor
      · intro hwt
        have : M.toCluster w ∈ q₁ ∪ q₂ := heq ▸ ⟨w, hwt, rfl⟩
        exact this.elim (fun h ↦ Or.inl ⟨hwt, h⟩) (fun h ↦ Or.inr ⟨hwt, h⟩)
      · rintro (⟨hwt, _⟩ | ⟨hwt, _⟩) <;> exact hwt
  | imp ψ χ ih₁ ih₂ =>
    rw [Formula.toMT0_imp, mt0Supports_box_iff_relImage M.rel_refl, mt0Supports_imp, supports_imp,
      M.upwardClosure_toCluster_image t]
    constructor
    · intro h q' hq' hψ
      let s : ModalTeam M.toModalModel := modalRelImage M.toModalModel t ∩ M.toCluster ⁻¹' q'
      have hs_img : M.toCluster '' s = q' := by
        rw [Set.image_inter_preimage, Set.inter_eq_right.mpr hq']
      exact hs_img ▸ (ih₂ s).mp (h s Set.inter_subset_left ((ih₁ s).mpr (hs_img.symm ▸ hψ)))
    · intro h s hs hψ
      exact (ih₂ s).mpr (h (M.toCluster '' s) (Set.image_mono hs) ((ih₁ s).mp hψ))

/-- View any intuitionistic Kripke model `M` as an $\mathsf{S4}$-modal Kripke model. -/
noncomputable def KripkeModel.toS4ModalModel (M : KripkeModel.{u, v} P) :
    S4ModalModel.{u, v} P where
  World := M.World
  rel := (· ≤ ·)
  val := fun w p ↦ by classical exact decide (w ∈ M.val p)
  rel_refl := fun _ ↦ le_rfl
  rel_trans := fun _ _ _ ↦ le_trans

/-- For any intuitionistic Kripke model `M`, its $\mathsf{S4}$ cluster skeleton
`M.toS4ModalModel.skeleton` is isomorphic to `M`. -/
theorem KripkeModel.skeleton_toS4ModalModel_supports_iff (M : KripkeModel.{u, v} P)
    (t : Team M) (φ : Formula P) :
    Supports M.toS4ModalModel.skeleton
      (M.toS4ModalModel.toCluster '' (t : ModalTeam M.toS4ModalModel.toModalModel)) φ ↔
    Supports M t φ := by
  classical
  let e : M.World ≃o M.toS4ModalModel.skeleton.World := {
    toFun := M.toS4ModalModel.toCluster
    invFun := Quotient.lift id fun a b ⟨hab, hba⟩ ↦ le_antisymm hab hba
    left_inv := fun _ ↦ rfl
    right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
    map_rel_iff' := Iff.rfl
  }
  have hval : ∀ p w, w ∈ M.val p ↔ e w ∈ M.toS4ModalModel.skeleton.val p := by
    intro p w
    let w' : M.toS4ModalModel.World := w
    change w ∈ M.val p ↔ M.toS4ModalModel.toCluster w' ∈ M.toS4ModalModel.skeleton.val p
    rw [S4ModalModel.toCluster_mem_skeleton_val_iff]
    constructor
    · intro hw u hwu
      have hu : u ∈ M.val p := (M.val p).upper hwu hw
      simp only [KripkeModel.toS4ModalModel, decide_eq_true_eq]
      exact hu
    · intro h
      have hw := h w le_rfl
      simpa [KripkeModel.toS4ModalModel] using hw
  exact (supports_of_iso (M₁ := M) (M₂ := M.toS4ModalModel.skeleton) e hval t φ).symm

/-- Gödel $\mathsf{S4}$ translation faithfulness:
$\models_{\mathsf{InqI}} \varphi \iff \models_{\mathsf{S4}\text{-}\mathsf{MT}_0} \varphi^\Box$. -/
theorem valid_iff_mt0S4Valid_toMT0 (φ : Formula P) :
    Valid.{u, v} φ ↔ MT0S4Valid.{u, v} φ.toMT0 := by
  constructor
  · intro h M t
    rw [mt0Supports_toMT0_iff_skeleton]
    exact valid_iff.mp h M.skeleton _
  · intro h
    rw [valid_iff]
    intro M t
    let t' : ModalTeam M.toS4ModalModel.toModalModel := t
    have h1 : MT0Supports M.toS4ModalModel.toModalModel t' φ.toMT0 := h M.toS4ModalModel t'
    have h2 : Supports M.toS4ModalModel.skeleton (M.toS4ModalModel.toCluster '' t') φ :=
      (mt0Supports_toMT0_iff_skeleton M.toS4ModalModel t' φ).mp h1
    exact (M.skeleton_toS4ModalModel_supports_iff t φ).mp h2

end ModalTeamTranslation
end Papers.arxiv_1704_01866
