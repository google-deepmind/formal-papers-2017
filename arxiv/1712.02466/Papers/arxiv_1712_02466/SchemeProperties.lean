module

public import Papers.arxiv_1712_02466.GeneralScheme
import Papers.arxiv_1712_02466.CapacityConverse

/-!
# General Capacity-Achieving Coded PIR Scheme and Properties

Construction of the general linear capacity-achieving coded PIR scheme (`Sections 5.2–5.4`),
verification of correctness, privacy, sub-packetization $L = K n^{M-1}$, optimal access number
$\omega = M K n^{M-1}$, download size, capacity achievement, sub-query rank invariance, and full
achievability of coded PIR capacity (`Theorem 1`).

## Main declarations

- `generalLinearCodedPIRScheme`: linear coded PIR scheme constructed from the bipartite
  allocations `dist2ServerSet`, `dist2ItemSet`, `dist1ItemSet` and query matrices
  `generalQueryMat` for $M \ge 2$ and $1 \le K < N$ (`Section 5.2`, `Section 5.4`).
- `generalLinearCodedPIRScheme_subpacketization`: sub-packetization $L = K n^{M-1}$ (Eq. (38)).
- `generalLinearCodedPIRScheme_accessNumber`: access number $\omega = M K n^{M-1}$ (Eq. (40)).
- `generalLinearCodedPIRScheme_entropy_A_single`: single-server answer entropy
  $H_q(\mathcal{A}_\theta^{(i)}) = \gamma_i$ (`Section 5.4`).
- `generalLinearCodedPIRScheme_downloadSize`: total download size
  $D(\theta) = K n^{M-1} / \mathcal{C}_{\mathrm{C-PIR}}$ (`Section 5.4`).
- `generalLinearCodedPIRScheme_isCapacityAchieving`: capacity achievement (`Section 5.4`).
- `generalLinearCodedPIRScheme_isSubQueryRankInvariant`: seed invariance of every sub-query matrix
  rank $\mathrm{rank}(\tilde{Q}_{\theta, \Lambda}^\Gamma(s))$.
- `codedPIR_exists_capacityAchieving`: full achievability of coded PIR capacity for all $M \ge 1$
  and $1 \le K \le N$ (`Theorem 1`).
- `sSup_pirRate_eq_codedPIRCapacity`: supremum characterization of coded PIR capacity over all
  coded PIR schemes (`Definition 1`, `Theorem 1`).

## Source correspondence

In `SCIS_coded_Scheme.tex` (`arXiv:1712.02466v3`):
- Definition 1 and Theorem 1:
  `codedPIR_exists_capacityAchieving`, `sSup_pirRate_eq_codedPIRCapacity`.
- Sections 5.2–5.4:
  `generalLinearCodedPIRScheme`, `generalLinearCodedPIRScheme_subpacketization`,
  `generalLinearCodedPIRScheme_accessNumber`, `generalLinearCodedPIRScheme_entropy_A_single`,
  `generalLinearCodedPIRScheme_downloadSize`, `generalLinearCodedPIRScheme_isCapacityAchieving`,
  `generalLinearCodedPIRScheme_isSubQueryRankInvariant`.
-/

public section

open scoped Papers.arxiv_1712_02466 BigOperators ENNReal Matrix Kronecker
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_1712_02466

/-- Discrete measurable space on permutations of a type. -/
local instance instMeasurableSpaceEquivPerm {α : Type*} : MeasurableSpace (Equiv.Perm α) := ⊤
local instance instMeasurableSingletonClassEquivPerm {α : Type*} :
    MeasurableSingletonClass (Equiv.Perm α) := ⟨fun _ ↦ trivial⟩
/-- Discrete measurable space on dependent sigma types. -/
local instance instMeasurableSpaceSigma {ι : Type*} {α : ι → Type*} :
    MeasurableSpace (Σ i, α i) := ⊤
local instance instMeasurableSingletonClassSigma {ι : Type*} {α : ι → Type*} :
    MeasurableSingletonClass (Σ i, α i) := ⟨fun _ ↦ trivial⟩
/-- Discrete measurable space on option types. -/
local instance instMeasurableSpaceOption {α : Type*} : MeasurableSpace (Option α) := ⊤
local instance instMeasurableSingletonClassOption {α : Type*} :
    MeasurableSingletonClass (Option α) := ⟨fun _ ↦ trivial⟩

/-! ### Auxiliary finite-distribution, linear-surjectivity, and decoding helpers -/

section Helpers

private lemma two_le_card_field (F : Type*) [Field F] [Fintype F] : 2 ≤ Fintype.card F :=
  Fintype.one_lt_card

private lemma reduced_n_pos {N K : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) :
    1 ≤ N / Nat.gcd N K := by
  have hK0 : 0 < K := by omega
  exact Nat.div_pos ((Nat.gcd_le_right N hK0).trans hKN) (Nat.gcd_pos_of_pos_right N hK0)

private lemma col_ne_zero_entry {F : Type*} [Field F] [DecidableEq F] {K N : ℕ}
    (hK : 1 ≤ K) {G : Matrix (Fin K) (Fin N) F} (hMDS : IsMDSGeneratorMatrix G) (i : Fin N) :
    ∃ k₀ : Fin K, G k₀ i ≠ 0 := by
  by_contra hall; push Not at hall; exact hMDS.col_ne_zero hK i (funext hall)

private lemma card_matrix_fin {α : Type*} [Fintype α] {m n : ℕ} :
    Fintype.card (Matrix (Fin m) (Fin n) α) = Fintype.card α ^ (m * n) := by
  change Fintype.card (Fin m → Fin n → α) = _
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    mul_comm n m]

private noncomputable def finMatEquiv (F : Type*) [Fintype F] {m n : ℕ} :
    Matrix (Fin m) (Fin n) (Fin (Fintype.card F)) ≃ Matrix (Fin m) (Fin n) F where
  toFun A := Matrix.of fun r c ↦ (Fintype.equivFin F).symm (A r c)
  invFun B := Matrix.of fun r c ↦ Fintype.equivFin F (B r c)
  left_inv A := by ext r c; simp
  right_inv B := by ext r c; simp

private noncomputable def finMatPiEquiv (F : Type*) [Fintype F] {M m n : ℕ} :
    (Fin M → Matrix (Fin m) (Fin n) (Fin (Fintype.card F))) ≃
      (Fin M → Matrix (Fin m) (Fin n) F) :=
  Equiv.piCongrRight fun _ ↦ finMatEquiv F

private lemma pmf_map_prod_equiv {α α' β β' : Type*} [Fintype α] [Nonempty α]
    [Fintype α'] [Nonempty α'] [Fintype β] [Nonempty β] [Fintype β'] [Nonempty β']
    (e₁ : α ≃ α') (e₂ : β ≃ β') :
    ((PMF.uniformFintype α).prod (PMF.uniformFintype β)).map
      (fun p : α × β ↦ (e₁ p.1, e₂ p.2)) =
    (PMF.uniformFintype α').prod (PMF.uniformFintype β') := by
  let eProd : α × β ≃ α' × β' := e₁.prodCongr e₂
  ext ⟨a', b'⟩
  rw [PMF.map_apply, tsum_eq_single (eProd.symm (a', b'))]
  · simp [eProd, PMF.prod_apply, PMF.uniformFintype_apply,
      Fintype.card_congr e₁, Fintype.card_congr e₂]
  · intro p hp
    split_ifs with h
    · exact absurd (eProd.eq_symm_apply.mpr h.symm) hp
    · rfl

private lemma pmf_map_uniformFintype_of_surjective_addMonoidHom {V W : Type*}
    [Fintype V] [AddCommGroup V] [Fintype W] [AddCommGroup W]
    (f : V →+ W) (hf : Function.Surjective f) :
    (PMF.uniformFintype V).map f = PMF.uniformFintype W := by
  classical
  let K : Finset V := Finset.univ.filter (fun v ↦ f v = 0)
  have hfib : ∀ y : W, (Finset.univ.filter (fun v ↦ f v = y)).card = K.card := fun y ↦ by
    obtain ⟨v₀, hv₀⟩ := hf y
    refine Finset.card_bij (fun v _ ↦ v - v₀) ?_ (fun _ _ _ _ h ↦ sub_left_inj.mp h) ?_
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, K] at hv ⊢
      rw [map_sub, hv, hv₀, sub_self]
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and, K] at hk ⊢
      exact ⟨k + v₀, by rw [map_add, hk, hv₀, zero_add], add_sub_cancel_right k v₀⟩
  have hsum : (∑ _ : W, K.card) = Fintype.card V :=
    (Finset.sum_congr rfl fun y _ ↦ (hfib y).symm).trans
      ((Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _).symm.trans Finset.card_univ)
  have hcard_eq : Fintype.card V = Fintype.card W * K.card := by
    rw [← hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hK0 : K.card ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_zero f⟩⟩
  ext y
  rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply]
  simp_rw [PMF.uniformFintype_apply]
  have hsum_y : (∑ v : V, if y = f v then (Fintype.card V : ℝ≥0∞)⁻¹ else 0) =
      (K.card : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
    have hfilt : (∑ v : V, if y = f v then (Fintype.card V : ℝ≥0∞)⁻¹ else 0) =
        ∑ _ ∈ Finset.univ.filter (fun v : V ↦ f v = y), (Fintype.card V : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun v _ ↦ by
        by_cases h₁ : y = f v <;> by_cases h₂ : f v = y <;> simp_all [eq_comm]
    rw [hfilt, Finset.sum_const, hfib y, nsmul_eq_mul]
  rw [hsum_y, hcard_eq, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm (Fintype.card W : ℝ≥0∞)⁻¹, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hK0) (ENNReal.natCast_ne_top _), one_mul]

private lemma pmf_map_prod_surjective_addMonoidHom {V S W : Type*}
    [Fintype V] [AddCommGroup V] [Fintype S] [Nonempty S] [Fintype W] [AddCommGroup W]
    (g : S → V →+ W) (hg : ∀ s : S, Function.Surjective (g s)) :
    ((PMF.uniformFintype V).prod (PMF.uniformFintype S)).map (fun ω : V × S ↦ g ω.2 ω.1) =
      PMF.uniformFintype W := by
  classical
  ext y
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ s : S,
      (∑ v : V, if y = g s v then
        (PMF.uniformFintype V).prod (PMF.uniformFintype S) (v, s) else 0) =
      PMF.uniformFintype S s * PMF.uniformFintype W y := fun s ↦ by
    have hs : (PMF.uniformFintype V).map (g s) y = PMF.uniformFintype W y :=
      congrArg (fun p : PMF W ↦ p y)
        (pmf_map_uniformFintype_of_surjective_addMonoidHom (g s) (hg s))
    rw [PMF.map_apply, tsum_fintype] at hs
    rw [← hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by
      by_cases hv : y = g s v <;> simp [hv, PMF.prod_apply, mul_comm]
  simp_rw [hinner, ← Finset.sum_mul]
  have hsum1 : ∑ s : S, PMF.uniformFintype S s = 1 := by
    simp only [PMF.uniformFintype_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  rw [hsum1, one_mul]

private lemma entropyBaseQ_of_surj_addMonoidHom {F V W S Y V₀ : Type*}
    [Fintype F]
    [Finite V] [AddCommGroup V]
    [Fintype W] [AddCommGroup W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype V₀] [Nonempty V₀] [MeasurableSpace V₀] [MeasurableSingletonClass V₀]
    (hF : 2 ≤ Fintype.card F) {m : ℕ} (hcard : Fintype.card W = Fintype.card F ^ m)
    (eV : V₀ ≃ V) (T : S → V →+ W) (hsurj : ∀ s, Function.Surjective (T s))
    (enc : W → Y) (henc : Function.Injective enc)
    (A : V₀ × S → Y) (hA : A = fun ω ↦ enc (T ω.2 (eV ω.1))) :
    entropyBaseQ F A ((PMF.uniformFintype V₀).prod (PMF.uniformFintype S)).toMeasure = m := by
  cases nonempty_fintype V
  let P₀ := ((PMF.uniformFintype V₀).prod (PMF.uniformFintype S)).toMeasure
  have hmap : P₀.map (fun ω : V₀ × S ↦ T ω.2 (eV ω.1)) =
      (PMF.uniformFintype W).toMeasure := by
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
    have hprod : ((PMF.uniformFintype V₀).prod (PMF.uniformFintype S)).map
        (fun ω : V₀ × S ↦ T ω.2 (eV ω.1)) =
        (((PMF.uniformFintype V₀).prod (PMF.uniformFintype S)).map
          (fun p : V₀ × S ↦ (eV p.1, (Equiv.refl S) p.2))).map
          (fun ω : V × S ↦ T ω.2 ω.1) := by rw [PMF.map_comp]; rfl
    rw [hprod, pmf_map_prod_equiv eV (Equiv.refl S),
      pmf_map_prod_surjective_addMonoidHom T hsurj]
  have hlog : Real.log (Fintype.card F) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card F))).ne'
  have hA' : A = enc ∘ (fun ω : V₀ × S ↦ T ω.2 (eV ω.1)) := by rw [hA]; rfl
  have hmap_ι : P₀.map A = ((PMF.uniformFintype W).map enc).toMeasure := by
    rw [hA', ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmap,
      PMF.toMeasure_map _ _ Measurable.of_discrete]
  rw [entropyBaseQ_def, InformationTheory.shannonEntropyRVReal_def, hmap_ι,
    InformationTheory.shannonEntropyReal_toMeasure,
    InformationTheory.pmfShannonEntropyReal_map_of_injective _ henc,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype W)).mpr rfl,
    hcard, Nat.cast_pow, Real.log_pow, mul_div_cancel_right₀ _ hlog]

private lemma desiredSlotEquiv_cast {N K M : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N)
    (θ : Fin M) {Λ₀ Λ₀' : {S : Finset (Fin M) // S ⊆ Finset.univ.erase θ}} (hΛ : Λ₀ = Λ₀')
    {r : Fin (subsumCount N K M (Λ₀.1.card + 1))}
    {r' : Fin (subsumCount N K M (Λ₀'.1.card + 1))} (hr : r.1 = r'.1) :
    desiredSlotEquiv N K M hM hK hKN θ ⟨Λ₀, r⟩ =
      desiredSlotEquiv N K M hM hK hKN θ ⟨Λ₀', r'⟩ := by subst hΛ; congr 2; exact Fin.ext hr

private lemma interfSlotEmb_cast {N K M : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N)
    (θ j : Fin M) {Λ Λ' : {S : Finset (Fin M) // S ⊆ Finset.univ.erase θ ∧ j ∈ S}}
    (hΛ : Λ = Λ') {r : Fin (subsumCount N K M Λ.1.card)}
    {r' : Fin (subsumCount N K M Λ'.1.card)} (hr : r.1 = r'.1) :
    interfSlotEmb N K M hM hK hKN θ j ⟨Λ, r⟩ =
      interfSlotEmb N K M hM hK hKN θ j ⟨Λ', r'⟩ := by subst hΛ; congr 2; exact Fin.ext hr

private lemma eraseSub {M : ℕ} (θ : Fin M) {Λ : Finset (Fin M)} (hθ : θ ∉ Λ) :
    Λ ⊆ Finset.univ.erase θ :=
  fun _ hx ↦ Finset.mem_erase.mpr ⟨fun h' ↦ hθ (h' ▸ hx), Finset.mem_univ _⟩

private lemma sum_dite_insert {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    {a : α} {s : Finset α} (ha : a ∉ s) (f : ∀ x, x ∈ insert a s → β) :
    (∑ x : α, if hx : x ∈ insert a s then f x hx else 0) =
      f a (Finset.mem_insert_self a s) +
        ∑ x : α, if hx : x ∈ s then f x (Finset.mem_insert_of_mem hx) else 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  have hl : (if hx : a ∈ insert a s then f a hx else 0) =
      f a (Finset.mem_insert_self a s) := by
    split_ifs with h
    · rfl
    · exact absurd (Finset.mem_insert_self a s) h
  have hr : (if hx : a ∈ s then f a (Finset.mem_insert_of_mem hx) else 0) = 0 := by
    simp [ha]
  rw [hl, hr, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
  by_cases hxs : x ∈ s
  · have hxins : x ∈ insert a s := Finset.mem_insert_of_mem hxs; simp [hxs, hxins]
  · have hxins : x ∉ insert a s := fun h ↦ hxs ((Finset.mem_insert.mp h).resolve_left hxa)
    simp [hxs, hxins]

private lemma exists_perm_comp_eq_of_inj {α β : Type*} [Finite α] [Finite β]
    {f₁ f₂ : β → α} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    ∃ τ : Equiv.Perm α, ∀ b : β, τ (f₂ b) = f₁ b := by
  classical
  cases nonempty_fintype α; cases nonempty_fintype β
  let S₁ : Finset α := Finset.univ.image f₁
  let S₂ : Finset α := Finset.univ.image f₂
  let e₁ : β ≃ Set.range f₁ := Equiv.ofInjective f₁ hf₁
  let e₂ : β ≃ Set.range f₂ := Equiv.ofInjective f₂ hf₂
  have hcompl : Fintype.card (S₂ᶜ : Finset α) = Fintype.card (S₁ᶜ : Finset α) := by
    simp only [Fintype.card_coe, Finset.card_compl, S₁, S₂,
      Finset.card_image_of_injective _ hf₁, Finset.card_image_of_injective _ hf₂]
  let eC : (S₂ᶜ : Finset α) ≃ (S₁ᶜ : Finset α) := Fintype.equivOfCardEq hcompl
  let toCompl : {x : α // x ∉ Set.range f₂} → (S₂ᶜ : Finset α) := fun z ↦
    ⟨z.1, Finset.mem_compl.mpr fun hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨b, _, hb⟩; exact z.2 ⟨b, hb⟩⟩
  let g : α → α := fun x ↦
    if hx : x ∈ Set.range f₂ then (e₁ (e₂.symm ⟨x, hx⟩)).1 else (eC (toCompl ⟨x, hx⟩)).1
  have hg_inj : Function.Injective g := by
    intro x y hxy; dsimp only [g] at hxy
    split_ifs at hxy with hx hy hy
    · exact Subtype.mk.inj (e₂.symm.injective (e₁.injective (Subtype.ext hxy)))
    · have hm : (eC (toCompl ⟨y, hy⟩)).1 ∈ S₁ := by
        rw [← hxy]; exact Finset.mem_image_of_mem f₁ (Finset.mem_univ _)
      exact absurd hm (Finset.mem_compl.mp (eC (toCompl ⟨y, hy⟩)).2)
    · have hm : (eC (toCompl ⟨x, hx⟩)).1 ∈ S₁ := by
        rw [hxy]; exact Finset.mem_image_of_mem f₁ (Finset.mem_univ _)
      exact absurd hm (Finset.mem_compl.mp (eC (toCompl ⟨x, hx⟩)).2)
    · exact congrArg Subtype.val (eC.injective (Subtype.ext hxy))
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), fun b ↦ ?_⟩
  rw [Equiv.ofBijective_apply]; dsimp only [g]
  split_ifs with hb'
  · have heq : (⟨f₂ b, hb'⟩ : Set.range f₂) = e₂ b := rfl
    rw [heq, e₂.symm_apply_apply]; rfl
  · exact absurd ⟨b, rfl⟩ hb'

private lemma generalQueryMat_apply_of_mem {F : Type*} [CommRing F] {M N K : ℕ}
    (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N) (θ : Fin M)
    (π : Fin M → Equiv.Perm (Fin ((N / Nat.gcd N K) ^ (M - 1))))
    (i : Fin N) (j : Fin M) (Λ : {S : Finset (Fin M) // S.Nonempty})
    (h : Fin (serverGroupMult N K M i Λ.1.card)) (row : Fin ((N / Nat.gcd N K) ^ (M - 1)))
    (hj : j ∈ Λ.1) :
    generalQueryMat F M N K hM hK hKN θ π i j row (generalColEquiv N K M i ⟨Λ, h⟩) =
      if row = queryColTarget hM hK hKN θ π i j Λ.1 hj h then 1 else 0 := by
  rw [generalQueryMat_apply]; dsimp only; rw [Equiv.symm_apply_apply]; dsimp only; simp [hj]

private lemma generalQueryMat_apply_of_notMem {F : Type*} [CommRing F] {M N K : ℕ}
    (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N) (θ : Fin M)
    (π : Fin M → Equiv.Perm (Fin ((N / Nat.gcd N K) ^ (M - 1))))
    (i : Fin N) (j : Fin M) (Λ : {S : Finset (Fin M) // S.Nonempty})
    (h : Fin (serverGroupMult N K M i Λ.1.card)) (row : Fin ((N / Nat.gcd N K) ^ (M - 1)))
    (hj : j ∉ Λ.1) :
    generalQueryMat F M N K hM hK hKN θ π i j row (generalColEquiv N K M i ⟨Λ, h⟩) = 0 := by
  rw [generalQueryMat_apply]; dsimp only; rw [Equiv.symm_apply_apply]; dsimp only; simp [hj]

private lemma generalAnsCol_apply {F : Type*} [Field F] {M N K : ℕ}
    (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N) (G : Matrix (Fin K) (Fin N) F)
    (θ : Fin M) (π : Fin M → Equiv.Perm (Fin ((N / Nat.gcd N K) ^ (M - 1))))
    (w : Fin M → Matrix (Fin K) (Fin ((N / Nat.gcd N K) ^ (M - 1))) F)
    (i : Fin N) (Λ : Finset (Fin M)) (hne : Λ.Nonempty)
    (h : Fin (serverGroupMult N K M i Λ.card)) :
    (∑ j : Fin M,
      (Matrix.of fun (_ : Fin 1) (c : Fin ((N / Nat.gcd N K) ^ (M - 1))) ↦
        ∑ r : Fin K, G r i * w j r c) * generalQueryMat F M N K hM hK hKN θ π i j)
      0 (generalColEquiv N K M i ⟨⟨Λ, hne⟩, h⟩) =
      ∑ k' : Fin K, G k' i * (∑ j : Fin M, if hj : j ∈ Λ then
        w j k' (queryColTarget hM hK hKN θ π i j Λ hj h) else 0) := by
  classical
  rw [Matrix.sum_apply]
  have hterm : ∀ j : Fin M,
      ((Matrix.of fun (_ : Fin 1) (c : Fin ((N / Nat.gcd N K) ^ (M - 1))) ↦
          ∑ r : Fin K, G r i * w j r c) *
        generalQueryMat F M N K hM hK hKN θ π i j) 0 (generalColEquiv N K M i ⟨⟨Λ, hne⟩, h⟩) =
        ∑ k' : Fin K, G k' i * (if hj : j ∈ Λ then
          w j k' (queryColTarget hM hK hKN θ π i j Λ hj h) else 0) := fun j ↦ by
    rw [Matrix.mul_apply]
    by_cases hj : j ∈ Λ
    · simp_rw [Matrix.of_apply, generalQueryMat_apply_of_mem hM hK hKN θ π i j ⟨Λ, hne⟩ h _ hj]
      rw [Finset.sum_eq_single (queryColTarget hM hK hKN θ π i j Λ hj h)]
      · simp [hj]
      · intro y _ hy; simp [hy]
      · intro hy; exact absurd (Finset.mem_univ _) hy
    · simp [hj]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k' _ ↦ (Finset.mul_sum _ _ _).symm

private noncomputable def mdsSolve {F : Type*} [Field F] {K N : ℕ}
    (G : Matrix (Fin K) (Fin N) F) {Γ : Finset (Fin N)} (eΓ : Fin K ≃ Γ)
    (v : Γ → F) : Fin K → F :=
  let B := G.submatrix id fun k : Fin K ↦ (eΓ k).1
  fun k ↦ (Bᵀ⁻¹ * Matrix.of fun k₀ (_ : Fin 1) ↦ v (eΓ k₀)) k 0

private lemma mdsSolve_eq {F : Type*} [Field F] [DecidableEq F] {K N : ℕ}
    (hK : 1 ≤ K) {G : Matrix (Fin K) (Fin N) F} (hMDS : IsMDSGeneratorMatrix G)
    {Γ : Finset (Fin N)} (eΓ : Fin K ≃ Γ) (v : Γ → F) (q : Fin K → F)
    (hv : ∀ i : Γ, v i = ∑ k' : Fin K, G k' i.1 * q k') :
    mdsSolve G eΓ v = q := by
  let B := G.submatrix id fun k : Fin K ↦ (eΓ k).1
  have hdet : IsUnit Bᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det Bᵀ).mp
      ((Matrix.isUnit_transpose B).mpr (hMDS.isUnit_submatrix hK eΓ))
  have hV : Matrix.of (fun k₀ (_ : Fin 1) ↦ v (eΓ k₀)) =
      Bᵀ * Matrix.of fun k' (_ : Fin 1) ↦ q k' := by
    ext k₀ c₀; obtain rfl : c₀ = 0 := Subsingleton.elim c₀ 0
    rw [Matrix.of_apply, hv (eΓ k₀), Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k' _ ↦ by simp [B]
  funext k
  change (Bᵀ⁻¹ * Matrix.of fun k₀ (_ : Fin 1) ↦ v (eΓ k₀)) k 0 =
    (Matrix.of fun k' (_ : Fin 1) ↦ q k') k 0
  rw [hV, Matrix.nonsing_inv_mul_cancel_left _ _ hdet]

private noncomputable def generalDecodeInterf {F : Type*} [Field F]
    {M N K : ℕ} (hK : 1 ≤ K) (hKN : K < N) (G : Matrix (Fin K) (Fin N) F)
    (ansVec : ∀ i : Fin N, Matrix (Fin 1) (Fin (generalGamma N K M i)) F)
    (Λ : Finset (Fin M)) (hne : Λ.Nonempty) (r : Fin (subsumCount N K M Λ.card)) :
    Fin K → F :=
  mdsSolve G (finsetElemEquiv _ (card_dist2ServerSet hK hKN r)) fun s ↦
    have hcard2 : (dist2ItemSet N K M Λ.card s.1).card = serverGroupMult N K M s.1 Λ.card :=
      card_dist2ItemSet hK hKN (Finset.one_le_card.mpr hne) (by simpa using Λ.card_le_univ) s.1
    let h := (finsetElemEquiv _ hcard2).symm
      ⟨r, mem_dist2ServerSet_iff_mem_dist2ItemSet.mp s.2⟩
    ansVec s.1 0 (generalColEquiv N K M s.1 ⟨⟨Λ, hne⟩, h⟩)

private lemma generalDecodeInterf_eq {F : Type*} [Field F] [DecidableEq F]
    {M N K : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N)
    (G : Matrix (Fin K) (Fin N) F) (hMDS : IsMDSGeneratorMatrix G)
    (θ : Fin M) (π : Fin M → Equiv.Perm (Fin ((N / Nat.gcd N K) ^ (M - 1))))
    (w : Fin M → Matrix (Fin K) (Fin ((N / Nat.gcd N K) ^ (M - 1))) F)
    (ansVec : ∀ i : Fin N, Matrix (Fin 1) (Fin (generalGamma N K M i)) F)
    (hans : ∀ i, ansVec i = ∑ j : Fin M,
      (Matrix.of fun (_ : Fin 1) (c : Fin ((N / Nat.gcd N K) ^ (M - 1))) ↦
        ∑ r : Fin K, G r i * w j r c) * generalQueryMat F M N K hM hK hKN θ π i j)
    {Λ : Finset (Fin M)} (hne : Λ.Nonempty) (hθ : θ ∉ Λ)
    (r : Fin (subsumCount N K M Λ.card)) (k : Fin K) :
    generalDecodeInterf hK hKN G ansVec Λ hne r k =
      ∑ j : Fin M, if hj : j ∈ Λ then
        w j k (π j (interfSlotEmb N K M hM hK hKN θ j ⟨⟨Λ, eraseSub θ hθ, hj⟩, r⟩))
      else 0 := by
  dsimp only [generalDecodeInterf]
  let q : Fin K → F := fun k' ↦ ∑ j : Fin M, if hj : j ∈ Λ then
    w j k' (π j (interfSlotEmb N K M hM hK hKN θ j ⟨⟨Λ, eraseSub θ hθ, hj⟩, r⟩)) else 0
  change mdsSolve G _ _ k = q k
  refine congrFun (mdsSolve_eq hK hMDS _ _ q fun s ↦ ?_) k
  have hcard2 : (dist2ItemSet N K M Λ.card s.1).card = serverGroupMult N K M s.1 Λ.card :=
    card_dist2ItemSet hK hKN (Finset.one_le_card.mpr hne) (by simpa using Λ.card_le_univ) s.1
  have hr : r ∈ dist2ItemSet N K M Λ.card s.1 :=
    mem_dist2ServerSet_iff_mem_dist2ItemSet.mp s.2
  set h := (finsetElemEquiv _ hcard2).symm ⟨r, hr⟩
  rw [hans s.1, generalAnsCol_apply]
  refine Finset.sum_congr rfl fun k' _ ↦ congrArg (G k' s.1 * ·) ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · rw [queryColTarget_of_notMem hM hK hKN θ π s.1 j hj hθ h hcard2]
    have hr_eq : (finsetElemEquiv (dist2ItemSet N K M Λ.card s.1) hcard2 h).1 = r :=
      congrArg Subtype.val ((finsetElemEquiv _ hcard2).apply_symm_apply ⟨r, hr⟩)
    rw [hr_eq]
  · rfl

private noncomputable def generalDecodeCol {F : Type*} [Field F]
    {M N K : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N)
    (G : Matrix (Fin K) (Fin N) F) (θ : Fin M)
    (ansVec : ∀ i : Fin N, Matrix (Fin 1) (Fin (generalGamma N K M i)) F)
    (π : Fin M → Equiv.Perm (Fin ((N / Nat.gcd N K) ^ (M - 1))))
    (x : Fin ((N / Nat.gcd N K) ^ (M - 1))) : Fin K → F :=
  let p₀ := (desiredSlotEquiv N K M hM hK hKN θ).symm ((π θ).symm x)
  let Λ := insert θ p₀.1.1
  have hθΛ₀ : θ ∉ p₀.1.1 := fun h ↦ (Finset.mem_erase.mp (p₀.1.2 h)).1 rfl
  have hne : Λ.Nonempty := ⟨θ, Finset.mem_insert_self θ p₀.1.1⟩
  have hΛ₀M : p₀.1.1.card < M := by
    have hsub := Finset.card_le_card p₀.1.2
    simp only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin] at hsub; omega
  have hcard_eq : Λ.card = p₀.1.1.card + 1 := Finset.card_insert_of_notMem hθΛ₀
  mdsSolve G (finsetElemEquiv _ (card_dist2ServerSet hK hKN p₀.2)) fun s ↦
    have hcard2' : (dist2ItemSet N K M (p₀.1.1.card + 1) s.1).card =
        serverGroupMult N K M s.1 Λ.card := by
      rw [hcard_eq]; exact card_dist2ItemSet hK hKN (by omega) (by omega) s.1
    let h' := (finsetElemEquiv _ hcard2').symm
      ⟨p₀.2, mem_dist2ServerSet_iff_mem_dist2ItemSet.mp s.2⟩
    let raw := ansVec s.1 0 (generalColEquiv N K M s.1 ⟨⟨Λ, hne⟩, h'⟩)
    if hne₀ : p₀.1.1.Nonempty then
      have hcard1 : (dist1ItemSet N K M p₀.1.1.card s.1).card =
          serverGroupMult N K M s.1 Λ.card := by
        rw [hcard_eq]; exact card_dist1ItemSet hK hKN (Finset.one_le_card.mpr hne₀) hΛ₀M s.1
      let r₁ := (finsetElemEquiv _ hcard1 h').1
      raw - ∑ k' : Fin K, G k' s.1 * generalDecodeInterf hK hKN G ansVec p₀.1.1 hne₀ r₁ k'
    else raw

private lemma generalDecodeCol_eq {F : Type*} [Field F] [DecidableEq F]
    {M N K : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N)
    (G : Matrix (Fin K) (Fin N) F) (hMDS : IsMDSGeneratorMatrix G)
    (θ : Fin M) (π : Fin M → Equiv.Perm (Fin ((N / Nat.gcd N K) ^ (M - 1))))
    (w : Fin M → Matrix (Fin K) (Fin ((N / Nat.gcd N K) ^ (M - 1))) F)
    (ansVec : ∀ i : Fin N, Matrix (Fin 1) (Fin (generalGamma N K M i)) F)
    (hans : ∀ i, ansVec i = ∑ j : Fin M,
      (Matrix.of fun (_ : Fin 1) (c : Fin ((N / Nat.gcd N K) ^ (M - 1))) ↦
        ∑ r : Fin K, G r i * w j r c) * generalQueryMat F M N K hM hK hKN θ π i j)
    (x : Fin ((N / Nat.gcd N K) ^ (M - 1))) (k : Fin K) :
    generalDecodeCol hM hK hKN G θ ansVec π x k = w θ k x := by
  dsimp only [generalDecodeCol]
  let p₀ := (desiredSlotEquiv N K M hM hK hKN θ).symm ((π θ).symm x)
  let Λ := insert θ p₀.1.1
  have hθΛ : θ ∈ Λ := Finset.mem_insert_self θ p₀.1.1
  have hθΛ₀ : θ ∉ p₀.1.1 := fun h ↦ (Finset.mem_erase.mp (p₀.1.2 h)).1 rfl
  have hne : Λ.Nonempty := ⟨θ, hθΛ⟩
  have hΛ₀M : p₀.1.1.card < M := by
    have hsub := Finset.card_le_card p₀.1.2
    simp only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin] at hsub; omega
  have hcard_eq : Λ.card = p₀.1.1.card + 1 := Finset.card_insert_of_notMem hθΛ₀
  have hErase : Λ.erase θ = p₀.1.1 := Finset.erase_insert hθΛ₀
  have hEraseCard : (Λ.erase θ).card + 1 = p₀.1.1.card + 1 :=
    congrArg (· + 1) (congrArg Finset.card hErase)
  refine congrFun (mdsSolve_eq hK hMDS _ _ (fun k' ↦ w θ k' x) fun s ↦ ?_) k
  have hr' : p₀.2 ∈ dist2ItemSet N K M (p₀.1.1.card + 1) s.1 :=
    mem_dist2ServerSet_iff_mem_dist2ItemSet.mp s.2
  have hcard2' : (dist2ItemSet N K M (p₀.1.1.card + 1) s.1).card =
      serverGroupMult N K M s.1 Λ.card := by
    rw [hcard_eq]; exact card_dist2ItemSet hK hKN (by omega) (by omega) s.1
  set h' := (finsetElemEquiv (dist2ItemSet N K M (p₀.1.1.card + 1) s.1) hcard2').symm ⟨p₀.2, hr'⟩
  have hself_qt : queryColTarget hM hK hKN θ π s.1 θ Λ hθΛ h' = x := by
    have hcard_erase : (dist2ItemSet N K M ((Λ.erase θ).card + 1) s.1).card =
        serverGroupMult N K M s.1 Λ.card := by rw [hEraseCard]; exact hcard2'
    rw [queryColTarget_of_mem_self hM hK hKN θ π s.1 hθΛ h' hcard_erase]
    have hr_val :
        (finsetElemEquiv (dist2ItemSet N K M ((Λ.erase θ).card + 1) s.1) hcard_erase h').1.1 =
          p₀.2.1 := by
      have hval : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂)
          (hk₁ : (dist2ItemSet N K M m₁ s.1).card = serverGroupMult N K M s.1 Λ.card)
          (hk₂ : (dist2ItemSet N K M m₂ s.1).card = serverGroupMult N K M s.1 Λ.card),
          (finsetElemEquiv (dist2ItemSet N K M m₁ s.1) hk₁ h').1.1 =
            (finsetElemEquiv (dist2ItemSet N K M m₂ s.1) hk₂ h').1.1 := by
        intro _ _ hm _ _; subst hm; rfl
      rw [hval hEraseCard hcard_erase hcard2']
      exact congrArg (fun z ↦ z.1.1)
        ((finsetElemEquiv _ hcard2').apply_symm_apply ⟨p₀.2, hr'⟩)
    have hΛ_sub : (⟨Λ.erase θ, fun _ hx ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩⟩ :
        {S : Finset (Fin M) // S ⊆ Finset.univ.erase θ}) = p₀.1 := Subtype.ext hErase
    rw [desiredSlotEquiv_cast hM hK hKN θ hΛ_sub hr_val]
    change π θ (desiredSlotEquiv N K M hM hK hKN θ p₀) = x
    simp [p₀]
  have hraw2 : ansVec s.1 0 (generalColEquiv N K M s.1 ⟨⟨Λ, hne⟩, h'⟩) =
      (∑ k' : Fin K, G k' s.1 * w θ k' x) +
      (∑ k' : Fin K, G k' s.1 * (∑ j : Fin M, if hj : j ∈ p₀.1.1 then
        w j k' (queryColTarget hM hK hKN θ π s.1 j Λ (Finset.mem_insert_of_mem hj) h')
        else 0)) := by
    rw [hans s.1, generalAnsCol_apply]
    have hsplit : ∀ k' : Fin K,
        (∑ j : Fin M, if hj : j ∈ Λ then
          w j k' (queryColTarget hM hK hKN θ π s.1 j Λ hj h') else 0) =
        w θ k' x + ∑ j : Fin M, if hj : j ∈ p₀.1.1 then
          w j k' (queryColTarget hM hK hKN θ π s.1 j Λ (Finset.mem_insert_of_mem hj) h')
          else 0 := fun k' ↦ by
      have hs := sum_dite_insert hθΛ₀ (fun j hj ↦
        w j k' (queryColTarget hM hK hKN θ π s.1 j Λ hj h'))
      change (∑ j : Fin M, if hj : j ∈ Λ then
        w j k' (queryColTarget hM hK hKN θ π s.1 j Λ hj h') else 0) = _ at hs
      rw [hs, hself_qt]
    simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
  split_ifs with hne₀
  · have hcard1 : (dist1ItemSet N K M p₀.1.1.card s.1).card =
        serverGroupMult N K M s.1 Λ.card := by
      rw [hcard_eq]; exact card_dist1ItemSet hK hKN (Finset.one_le_card.mpr hne₀) hΛ₀M s.1
    have hcard1_erase : (dist1ItemSet N K M (Λ.erase θ).card s.1).card =
        serverGroupMult N K M s.1 Λ.card := by rw [congrArg Finset.card hErase]; exact hcard1
    let r₁ := (finsetElemEquiv (dist1ItemSet N K M p₀.1.1.card s.1) hcard1 h').1
    have hinterf : ∀ k' : Fin K,
        generalDecodeInterf hK hKN G ansVec p₀.1.1 hne₀ r₁ k' =
          ∑ j : Fin M, if hj : j ∈ p₀.1.1 then
            w j k' (queryColTarget hM hK hKN θ π s.1 j Λ (Finset.mem_insert_of_mem hj) h')
          else 0 := fun k' ↦ by
      rw [generalDecodeInterf_eq hM hK hKN G hMDS θ π w ansVec hans hne₀ hθΛ₀ r₁ k']
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · have hjθ : j ≠ θ := fun h ↦ hθΛ₀ (h ▸ hj)
        rw [queryColTarget_of_mem_ne hM hK hKN θ π s.1 hjθ hθΛ
          (Finset.mem_insert_of_mem hj) h' hcard1_erase]
        congr 2
        have hΛ_sub : (⟨Λ.erase θ,
            ⟨fun _ hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩,
             Finset.mem_erase.mpr ⟨hjθ, Finset.mem_insert_of_mem hj⟩⟩⟩ :
            {S : Finset (Fin M) // S ⊆ Finset.univ.erase θ ∧ j ∈ S}) =
            ⟨p₀.1.1, eraseSub θ hθΛ₀, hj⟩ := Subtype.ext hErase
        have hr1_val :
            r₁.1 = (finsetElemEquiv (dist1ItemSet N K M (Λ.erase θ).card s.1)
              hcard1_erase h').1.1 := by
          have hval : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂)
              (hk₁ : (dist1ItemSet N K M m₁ s.1).card = serverGroupMult N K M s.1 Λ.card)
              (hk₂ : (dist1ItemSet N K M m₂ s.1).card = serverGroupMult N K M s.1 Λ.card),
              (finsetElemEquiv (dist1ItemSet N K M m₁ s.1) hk₁ h').1.1 =
                (finsetElemEquiv (dist1ItemSet N K M m₂ s.1) hk₂ h').1.1 := by
            intro _ _ hm _ _; subst hm; rfl
          exact (hval (congrArg Finset.card hErase) hcard1_erase hcard1).symm
        exact (interfSlotEmb_cast hM hK hKN θ j hΛ_sub hr1_val.symm).symm
      · rfl
    have hsum_eq : (∑ k' : Fin K, G k' s.1 *
        generalDecodeInterf hK hKN G ansVec p₀.1.1 hne₀ r₁ k') =
        ∑ k' : Fin K, G k' s.1 * (∑ j : Fin M, if hj : j ∈ p₀.1.1 then
          w j k' (queryColTarget hM hK hKN θ π s.1 j Λ (Finset.mem_insert_of_mem hj) h')
          else 0) :=
      Finset.sum_congr rfl fun k' _ ↦ congrArg (G k' s.1 * ·) (hinterf k')
    rw [hsum_eq, hraw2, add_sub_cancel_right]
  · rw [hraw2]
    have hsum0 : (∑ k' : Fin K, G k' s.1 * (∑ j : Fin M, if hj : j ∈ p₀.1.1 then
        w j k' (queryColTarget hM hK hKN θ π s.1 j Λ (Finset.mem_insert_of_mem hj) h')
        else 0)) = 0 :=
      Finset.sum_eq_zero fun k' _ ↦ by
        have h0 : (∑ j : Fin M, if hj : j ∈ p₀.1.1 then
            w j k' (queryColTarget hM hK hKN θ π s.1 j Λ (Finset.mem_insert_of_mem hj) h')
            else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            by_cases hj : j ∈ p₀.1.1
            · exact absurd ⟨j, hj⟩ hne₀
            · simp [hj]
        rw [h0, mul_zero]
    rw [hsum0, add_zero]

end Helpers

/-! ### General linear capacity-achieving coded PIR scheme (`Section 5.2–5.4`) -/

section GeneralSchemeDef

private lemma generalAns_que_eq {F : Type*} [Field F] [Fintype F]
    {M N K : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N)
    (θ : Fin M) (π : Fin M → Equiv.Perm (Fin ((N / Nat.gcd N K) ^ (M - 1))))
    (i : Fin N) (C_i : Fin M → Matrix (Fin 1) (Fin ((N / Nat.gcd N K) ^ (M - 1))) F) :
    let q : Σ i' : Fin N, Fin M →
        Matrix (Fin ((N / Nat.gcd N K) ^ (M - 1))) (Fin (generalGamma N K M i'))
          (Fin (Fintype.card F)) :=
      ⟨i, fun j ↦ Matrix.of fun r c ↦
        Fintype.equivFin F (generalQueryMat F M N K hM hK hKN θ π i j r c)⟩
    (if h : q.1 = i then
      (⟨i, Matrix.of fun r c ↦ Fintype.equivFin F
        ((∑ j : Fin M, C_i j * Matrix.of fun r' c' ↦
          (Fintype.equivFin F).symm ((h ▸ q.2) j r' c')) r c)⟩ :
        Σ i' : Fin N, Matrix (Fin 1) (Fin (generalGamma N K M i')) (Fin (Fintype.card F)))
    else ⟨i, 0⟩) =
      ⟨i, Matrix.of fun r c ↦ Fintype.equivFin F
        ((∑ j : Fin M, C_i j * generalQueryMat F M N K hM hK hKN θ π i j) r c)⟩ := by
  intro q
  split_ifs with h
  · congr 2
    refine Matrix.ext fun r c ↦
      congrArg (fun X : Matrix (Fin 1) (Fin (generalGamma N K M i)) F ↦
        Fintype.equivFin F (X r c)) (Finset.sum_congr rfl fun j _ ↦ ?_)
    congr 1; ext r' c'; exact (Fintype.equivFin F).symm_apply_apply _
  · exact absurd rfl h

/-- General linear coded PIR scheme constructed from the bipartite allocations `dist2ServerSet`,
`dist2ItemSet`, `dist1ItemSet` and query matrices `generalQueryMat` for $M \ge 2$ and
$1 \le K < N$ (`Section 5.2`, `Section 5.4`). -/
noncomputable def generalLinearCodedPIRScheme (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {M N K : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N)
    (G : Matrix (Fin K) (Fin N) F) (hMDS : IsMDSGeneratorMatrix G) :
    LinearCodedPIRScheme F M N K ((N / Nat.gcd N K) ^ (M - 1)) where
  Ω := (Fin M → Matrix (Fin K) (Fin ((N / Nat.gcd N K) ^ (M - 1))) (Fin (Fintype.card F))) ×
    (Fin M → Equiv.Perm (Fin ((N / Nat.gcd N K) ^ (M - 1))))
  P := ((PMF.uniformFintype
      (Fin M → Matrix (Fin K) (Fin ((N / Nat.gcd N K) ^ (M - 1))) (Fin (Fintype.card F)))).prod
    (PMF.uniformFintype (Fin M → Equiv.Perm (Fin ((N / Nat.gcd N K) ^ (M - 1)))))).toMeasure
  Seed := Fin M → Equiv.Perm (Fin ((N / Nat.gcd N K) ^ (M - 1)))
  Query := Σ i : Fin N,
    (Fin M → Matrix (Fin ((N / Nat.gcd N K) ^ (M - 1))) (Fin (generalGamma N K M i))
      (Fin (Fintype.card F)))
  Answer := Σ i : Fin N, Matrix (Fin 1) (Fin (generalGamma N K M i)) (Fin (Fintype.card F))
  G := G
  hMDS := hMDS
  W j ω := Matrix.of fun r c ↦ (Fintype.equivFin F).symm (ω.1 j r c)
  S ω := ω.2
  pS := PMF.uniformFintype (Fin M → Equiv.Perm (Fin ((N / Nat.gcd N K) ^ (M - 1))))
  law_W_S := by
    change ((PMF.uniformFintype _).prod (PMF.uniformFintype _)).toMeasure.map
        (fun p ↦ (finMatPiEquiv F p.1, (Equiv.refl _) p.2)) = _
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
    exact congrArg PMF.toMeasure (pmf_map_prod_equiv (finMatPiEquiv F) (Equiv.refl _))
  que θ π i := ⟨i, fun j ↦
    Matrix.of fun r c ↦ Fintype.equivFin F (generalQueryMat F M N K hM hK hKN θ π i j r c)⟩
  ans i q C_i := if h : q.1 = i then
    ⟨i, Matrix.of fun r c ↦ Fintype.equivFin F
      ((∑ j : Fin M, C_i j * Matrix.of fun r' c' ↦
        (Fintype.equivFin F).symm ((h ▸ q.2) j r' c')) r c)⟩
    else ⟨i, 0⟩
  correctness θ := by
    let eF := Fintype.equivFin F
    let Ltilde := (N / Nat.gcd N K) ^ (M - 1)
    let AnsT := Σ i : Fin N, Matrix (Fin 1) (Fin (generalGamma N K M i)) (Fin (Fintype.card F))
    let ansVec : (Fin N → AnsT) → ∀ i : Fin N, Matrix (Fin 1) (Fin (generalGamma N K M i)) F :=
      fun A i ↦ if h : (A i).1 = i then Matrix.of fun r c ↦ eF.symm ((h ▸ (A i).2) r c) else 0
    refine condEntropyBaseQ_eq_zero_of_eq_comp (F := F)
      Measurable.of_discrete.aemeasurable
      (g := fun t ↦ Matrix.of fun k x ↦ generalDecodeCol hM hK hKN G θ (ansVec t.1) t.2.2 x k)
      fun ω ↦ ?_
    rcases ω with ⟨w, π⟩
    ext k x; dsimp only [Matrix.of_apply]
    let w' : Fin M → Matrix (Fin K) (Fin Ltilde) F := finMatPiEquiv F w
    let C : Fin N → Fin M → Matrix (Fin 1) (Fin Ltilde) F :=
      fun i' j ↦ Matrix.of fun _ c ↦ ∑ r : Fin K, G r i' * w' j r c
    have hsigma : ∀ (i : Fin N) (a : AnsT)
        (Mat : Matrix (Fin 1) (Fin (generalGamma N K M i)) (Fin (Fintype.card F))),
        a = ⟨i, Mat⟩ → (if h : a.1 = i then Matrix.of fun r c ↦ eF.symm ((h ▸ a.2) r c) else 0) =
          Matrix.of fun r c ↦ eF.symm (Mat r c) := by
      rintro i a Mat rfl
      split_ifs with h
      · rfl
      · exact absurd rfl h
    have hans : ∀ i : Fin N, ansVec (fun i' ↦ if h : (⟨i', fun j ↦ Matrix.of fun r c ↦
          eF (generalQueryMat F M N K hM hK hKN θ π i' j r c)⟩ :
          Σ k : Fin N, Fin M →
            Matrix (Fin Ltilde) (Fin (generalGamma N K M k)) (Fin (Fintype.card F))).1 = i' then
        ⟨i', Matrix.of fun r c ↦ eF ((∑ j : Fin M, C i' j * Matrix.of fun r' c' ↦
          eF.symm ((h ▸ fun j ↦ Matrix.of fun r c ↦
            eF (generalQueryMat F M N K hM hK hKN θ π i' j r c)) j r' c')) r c)⟩
        else ⟨i', 0⟩) i =
        ∑ j : Fin M, C i j * generalQueryMat F M N K hM hK hKN θ π i j := fun i ↦ by
      dsimp only [ansVec]
      rw [hsigma i _ _ (generalAns_que_eq hM hK hKN θ π i (C i))]
      ext r c; exact eF.symm_apply_apply _
    exact (generalDecodeCol_eq hM hK hKN G hMDS θ π w' _ hans x k).symm
  privacy i θ θ' := by
    let eF := Fintype.equivFin F
    let Ltilde := (N / Nat.gcd N K) ^ (M - 1)
    let Seed := Fin M → Equiv.Perm (Fin Ltilde)
    have hperm : ∀ j : Fin M, ∃ τ : Equiv.Perm (Fin Ltilde),
        ∀ p : {p : Σ Λ : {Λ : Finset (Fin M) // Λ.Nonempty},
            Fin (serverGroupMult N K M i Λ.1.card) // j ∈ p.1.1},
          τ (queryColTarget hM hK hKN θ' (fun _ ↦ 1) i j p.1.1.1 p.2 p.1.2) =
            queryColTarget hM hK hKN θ (fun _ ↦ 1) i j p.1.1.1 p.2 p.1.2 := fun j ↦
      exists_perm_comp_eq_of_inj
        (fun p₁ p₂ h ↦ Subtype.ext (queryColTarget_inj hM hK hKN θ (fun _ ↦ 1) i j p₁.2 p₂.2 h))
        (fun p₁ p₂ h ↦ Subtype.ext (queryColTarget_inj hM hK hKN θ' (fun _ ↦ 1) i j p₁.2 p₂.2 h))
    choose τ hτ using hperm
    let Φ : Seed ≃ Seed := Equiv.piCongrRight fun j ↦ Equiv.mulRight (τ j)
    have hQ : ∀ π : Seed,
        generalQueryMat F M N K hM hK hKN θ' (Φ π) i =
          generalQueryMat F M N K hM hK hKN θ π i := fun π ↦ by
      funext j; ext row col
      obtain ⟨p, rfl⟩ := (generalColEquiv N K M i).surjective col
      by_cases hj : j ∈ p.1.1
      · rw [generalQueryMat_apply_of_mem hM hK hKN θ' (Φ π) i j p.1 p.2 row hj,
          generalQueryMat_apply_of_mem hM hK hKN θ π i j p.1 p.2 row hj,
          queryColTarget_perm hM hK hKN θ' (Φ π) i j p.1.1 hj p.2,
          queryColTarget_perm hM hK hKN θ π i j p.1.1 hj p.2]
        have hΦ : Φ π j (queryColTarget hM hK hKN θ' (fun _ ↦ 1) i j p.1.1 hj p.2) =
            π j (queryColTarget hM hK hKN θ (fun _ ↦ 1) i j p.1.1 hj p.2) := by
          change (π j * τ j) _ = π j _; rw [Equiv.Perm.mul_apply, hτ j ⟨p, hj⟩]
        rw [hΦ]
      · rw [generalQueryMat_apply_of_notMem hM hK hKN θ' (Φ π) i j p.1 p.2 row hj,
          generalQueryMat_apply_of_notMem hM hK hKN θ π i j p.1 p.2 row hj]
    let MatW := Fin M → Matrix (Fin K) (Fin Ltilde) (Fin (Fintype.card F))
    let Query := Σ i' : Fin N,
      (Fin M → Matrix (Fin Ltilde) (Fin (generalGamma N K M i')) (Fin (Fintype.card F)))
    let Answer := Σ i' : Fin N, Matrix (Fin 1) (Fin (generalGamma N K M i'))
      (Fin (Fintype.card F))
    let qOf : Fin M → MatW × Seed → Query := fun μ ω ↦
      ⟨i, fun j ↦ Matrix.of fun r c ↦ eF (generalQueryMat F M N K hM hK hKN μ ω.2 i j r c)⟩
    let cOf : MatW → Fin M → Matrix (Fin 1) (Fin Ltilde) F :=
      fun w j ↦ Matrix.of fun _ c ↦ ∑ r : Fin K, G r i * eF.symm (w j r c)
    let obs : Fin M → MatW × Seed →
        Query × Answer × (Fin M → Matrix (Fin 1) (Fin Ltilde) F) := fun μ ω ↦
      (qOf μ ω, (if h : (qOf μ ω).1 = i then ⟨i, Matrix.of fun r c ↦ eF ((∑ j : Fin M,
        cOf ω.1 j * Matrix.of fun r' c' ↦ eF.symm ((h ▸ (qOf μ ω).2) j r' c')) r c)⟩
        else ⟨i, 0⟩), cOf ω.1)
    change ((PMF.uniformFintype MatW).prod (PMF.uniformFintype Seed)).toMeasure.map (obs θ) =
      ((PMF.uniformFintype MatW).prod (PMF.uniformFintype Seed)).toMeasure.map (obs θ')
    have hP : ((PMF.uniformFintype MatW).prod (PMF.uniformFintype Seed)).toMeasure.map
        (fun ω : MatW × Seed ↦ ((Equiv.refl MatW) ω.1, Φ ω.2)) =
      ((PMF.uniformFintype MatW).prod (PMF.uniformFintype Seed)).toMeasure := by
      rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
      exact congrArg PMF.toMeasure (pmf_map_prod_equiv (Equiv.refl MatW) Φ)
    have hcomp : obs θ' ∘ (fun ω : MatW × Seed ↦ ((Equiv.refl MatW) ω.1, Φ ω.2)) = obs θ := by
      funext ω; rcases ω with ⟨w, π⟩
      dsimp only [Function.comp_apply, Equiv.refl_apply, obs, qOf]; rw [hQ π]
    conv_rhs => rw [← hP]
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete, hcomp]
  γ := generalGamma N K M
  queryMat := generalQueryMat F M N K hM hK hKN
  que_eq i :=
    ⟨⟨fun M_i ↦ ⟨i, fun j ↦ Matrix.of fun r c ↦ Fintype.equivFin F (M_i j r c)⟩,
      fun _ _ h ↦ by
        have heq := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        ext j r c
        exact (Fintype.equivFin F).injective
          (congrFun (congrFun (congrFun heq j) r) c)⟩,
     fun _ _ ↦ rfl⟩
  ans_linear i :=
    ⟨⟨fun A_i ↦ ⟨i, Matrix.of fun r c ↦ Fintype.equivFin F (A_i r c)⟩,
      fun _ _ h ↦ by
        have heq := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        ext r c; exact (Fintype.equivFin F).injective (congrFun (congrFun heq r) c)⟩,
     fun θ π C_i ↦ generalAns_que_eq hM hK hKN θ π i C_i⟩

private lemma generalLinearCodedPIRScheme_queryMat_eq (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {M N K : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N)
    (G : Matrix (Fin K) (Fin N) F) (hMDS : IsMDSGeneratorMatrix G) :
    (generalLinearCodedPIRScheme F hM hK hKN G hMDS).queryMat =
      generalQueryMat F M N K hM hK hKN := rfl

end GeneralSchemeDef

/-! ### Properties of the general scheme (`Section 5.4`) -/

section SchemeProperties

/-- Sub-packetization of `generalLinearCodedPIRScheme` equals $K n^{M - 1}$ (`Section 5.3`,
Eq. (38)). -/
theorem generalLinearCodedPIRScheme_subpacketization (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {M N K : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N)
    (G : Matrix (Fin K) (Fin N) F) (hMDS : IsMDSGeneratorMatrix G) :
    (generalLinearCodedPIRScheme F hM hK hKN G hMDS).subpacketization =
      K * (N / Nat.gcd N K) ^ (M - 1) := rfl

/-- Access number of `generalLinearCodedPIRScheme` equals $M K n^{M - 1}$ (`Section 5.3`,
Eq. (40)). -/
theorem generalLinearCodedPIRScheme_accessNumber (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {M N K : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N)
    (G : Matrix (Fin K) (Fin N) F) (hMDS : IsMDSGeneratorMatrix G) :
    (generalLinearCodedPIRScheme F hM hK hKN G hMDS).accessNumber =
      M * K * (N / Nat.gcd N K) ^ (M - 1) := by
  rw [LinearCodedPIRScheme.accessNumber_def]
  have hpS : ∀ s : (generalLinearCodedPIRScheme F hM hK hKN G hMDS).Seed,
      (generalLinearCodedPIRScheme F hM hK hKN G hMDS).pS s ≠ 0 := fun s ↦ by
    let s' : Fin M → Equiv.Perm (Fin ((N / Nat.gcd N K) ^ (M - 1))) := s
    change PMF.uniformFintype _ s' ≠ 0; rw [PMF.uniformFintype_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hinner : ∀ θ : Fin M,
      (Finset.univ.sup fun s : (generalLinearCodedPIRScheme F hM hK hKN G hMDS).Seed ↦
        if (generalLinearCodedPIRScheme F hM hK hKN G hMDS).pS s ≠ 0 then
          ∑ i : Fin N, ∑ j : Fin M,
            nonzeroRows ((generalLinearCodedPIRScheme F hM hK hKN G hMDS).queryMat θ s i j)
        else 0) = M * K * (N / Nat.gcd N K) ^ (M - 1) := fun θ ↦ by
    have hconst : ∀ s : (generalLinearCodedPIRScheme F hM hK hKN G hMDS).Seed,
        (if (generalLinearCodedPIRScheme F hM hK hKN G hMDS).pS s ≠ 0 then
          ∑ i : Fin N, ∑ j : Fin M,
            nonzeroRows ((generalLinearCodedPIRScheme F hM hK hKN G hMDS).queryMat θ s i j)
        else 0) = M * K * (N / Nat.gcd N K) ^ (M - 1) := fun s ↦ by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hpS s) h),
        generalLinearCodedPIRScheme_queryMat_eq]
      exact total_nonzeroRows_generalQueryMat hM hK hKN θ s
    simp_rw [hconst]
    exact Finset.sup_const ⟨(fun _ ↦ 1 :
      Fin M → Equiv.Perm (Fin ((N / Nat.gcd N K) ^ (M - 1)))), Finset.mem_univ _⟩ _
  simp_rw [hinner]
  exact Finset.sup_const ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _

/-- Base-$q$ Shannon entropy of each single server's answer in `generalLinearCodedPIRScheme`
equals $\gamma_i$ (`Section 5.4`). -/
theorem generalLinearCodedPIRScheme_entropy_A_single (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {M N K : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N)
    (G : Matrix (Fin K) (Fin N) F) (hMDS : IsMDSGeneratorMatrix G)
    (θ : Fin M) (i : Fin N) :
    entropyBaseQ F ((generalLinearCodedPIRScheme F hM hK hKN G hMDS).A_rv θ i)
      (generalLinearCodedPIRScheme F hM hK hKN G hMDS).P = generalGamma N K M i := by
  let Ltilde := (N / Nat.gcd N K) ^ (M - 1)
  let V := Fin M → Matrix (Fin K) (Fin Ltilde) F
  let Seed := Fin M → Equiv.Perm (Fin Ltilde)
  let W := Matrix (Fin 1) (Fin (generalGamma N K M i)) F
  let eF := Fintype.equivFin F
  let T : Seed → V →+ W := fun π ↦
    { toFun := fun w ↦ ∑ j : Fin M,
        (Matrix.of fun (_ : Fin 1) (c : Fin Ltilde) ↦ ∑ r : Fin K, G r i * w j r c) *
          generalQueryMat F M N K hM hK hKN θ π i j
      map_zero' := Finset.sum_eq_zero fun j _ ↦ by
        have hz : (Matrix.of fun (_ : Fin 1) (c : Fin Ltilde) ↦
            ∑ r : Fin K, G r i * (0 : Fin M → Matrix (Fin K) (Fin Ltilde) F) j r c) = 0 := by
          ext r c; simp
        rw [hz, Matrix.zero_mul]
      map_add' := fun w₁ w₂ ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Matrix.add_mul]; congr 1; ext r c
        simp only [Matrix.of_apply, Matrix.add_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ mul_add _ _ _ }
  have hT_apply : ∀ (π : Seed) (w : V), T π w = ∑ j : Fin M,
      (Matrix.of fun (_ : Fin 1) (c : Fin Ltilde) ↦ ∑ r : Fin K, G r i * w j r c) *
        generalQueryMat F M N K hM hK hKN θ π i j := fun _ _ ↦ rfl
  have hsurj : ∀ π : Seed, Function.Surjective (T π) := by
    intro π y
    obtain ⟨k₀, hk₀⟩ := col_ne_zero_entry hK hMDS i
    have hbasis : ∀ col : Fin (generalGamma N K M i),
        ∃ w_col : V, T π w_col = Matrix.of fun (_ : Fin 1) c ↦ if c = col then 1 else 0 := by
      intro col
      let p := (generalColEquiv N K M i).symm col
      let j₀ := p.1.2.choose
      have hj₀ : j₀ ∈ p.1.1 := p.1.2.choose_spec
      let row₀ := queryColTarget hM hK hKN θ π i j₀ p.1.1 hj₀ p.2
      let w_col : V := fun j ↦
        Matrix.of fun k r ↦ if j = j₀ ∧ k = k₀ ∧ r = row₀ then (G k₀ i)⁻¹ else 0
      refine ⟨w_col, ?_⟩
      ext r₀ c; obtain rfl : r₀ = 0 := Subsingleton.elim r₀ 0
      rw [hT_apply, Matrix.sum_apply, Finset.sum_eq_single j₀]
      · rw [Matrix.mul_apply, Finset.sum_eq_single row₀]
        · rw [Matrix.of_apply, Finset.sum_eq_single k₀]
          · simp only [w_col, Matrix.of_apply, and_self, ↓reduceIte, mul_inv_cancel₀ hk₀,
              one_mul]
            by_cases hc : c = col
            · subst hc; simp [generalQueryMat_apply, p, hj₀, row₀]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
              by_contra hne0
              have h1 : generalQueryMat F M N K hM hK hKN θ π i j₀ row₀ col ≠ 0 := by
                simp [generalQueryMat_apply, p, hj₀, row₀]
              exact hc (generalQueryMat_row_unique hM hK hKN θ π i j₀ row₀ hne0 h1)
          · intro k _ hk; simp [w_col, hk]
          · intro hk; exact absurd (Finset.mem_univ k₀) hk
        · intro r _ hr
          have h0 : (∑ k : Fin K, G k i * w_col j₀ k r) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by simp [w_col, hr]
          simp [h0]
        · intro hr; exact absurd (Finset.mem_univ row₀) hr
      · intro j _ hj; rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have h0 : (∑ k : Fin K, G k i * w_col j k r) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [w_col, hj]
        simp [h0]
      · intro hj; exact absurd (Finset.mem_univ j₀) hj
    choose w_basis hw_basis using hbasis
    refine ⟨∑ col : Fin (generalGamma N K M i), (y 0 col) • w_basis col, ?_⟩
    have hT_smul : ∀ (c : F) (v : V), T π (c • v) = c • T π v := fun c v ↦ by
      rw [hT_apply, hT_apply, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Matrix.smul_mul]; congr 1; ext r' c'
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ mul_left_comm _ _ _
    have hT_sum : T π (∑ col : Fin (generalGamma N K M i), (y 0 col) • w_basis col) =
        ∑ col : Fin (generalGamma N K M i), (y 0 col) • T π (w_basis col) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun col _ ↦ hT_smul _ _
    rw [hT_sum]; ext r₀ col₀; obtain rfl : r₀ = 0 := Subsingleton.elim r₀ 0
    rw [Matrix.sum_apply]
    rw [Finset.sum_congr rfl fun c _ ↦ by
      rw [hw_basis, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]]
    rw [Finset.sum_eq_single col₀]
    · split_ifs with h
      · exact mul_one _
      · exact absurd rfl h
    · intro c _ hc
      split_ifs with heq
      · exact absurd heq.symm hc
      · exact mul_zero _
    · intro hcol; exact absurd (Finset.mem_univ col₀) hcol
  let enc : W → (generalLinearCodedPIRScheme F hM hK hKN G hMDS).Answer :=
    fun A ↦ ⟨i, Matrix.of fun r c ↦ eF (A r c)⟩
  have henc_inj : Function.Injective enc := fun a b h ↦ by
    have heq := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    ext r c; exact eF.injective (congrFun (congrFun heq r) c)
  have hcomp : (generalLinearCodedPIRScheme F hM hK hKN G hMDS).A_rv θ i =
      fun ω ↦ enc (T ω.2 (finMatPiEquiv F ω.1)) := by
    funext ω; rcases ω with ⟨w, π⟩
    dsimp only [CodedPIRScheme.A_rv_apply, CodedPIRScheme.Q_rv_apply,
      generalLinearCodedPIRScheme, enc, T]
    exact generalAns_que_eq hM hK hKN θ π i
      (fun j ↦ Matrix.of fun (_ : Fin 1) (c : Fin Ltilde) ↦
        ∑ r : Fin K, G r i * (finMatPiEquiv F w) j r c)
  have hcardW : Fintype.card W = Fintype.card F ^ (generalGamma N K M i) := by
    rw [card_matrix_fin, one_mul]
  exact entropyBaseQ_of_surj_addMonoidHom (two_le_card_field F) hcardW (finMatPiEquiv F)
    T hsurj enc henc_inj _ hcomp

/-- Download size of `generalLinearCodedPIRScheme` equals
$(K n^{M - 1}) / \mathcal{C}_{\mathrm{C-PIR}}$ (`Section 5.4`). -/
theorem generalLinearCodedPIRScheme_downloadSize (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {M N K : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N)
    (G : Matrix (Fin K) (Fin N) F) (hMDS : IsMDSGeneratorMatrix G)
    (θ : Fin M) :
    (generalLinearCodedPIRScheme F hM hK hKN G hMDS).downloadSize θ =
      ((K * (N / Nat.gcd N K) ^ (M - 1) : ℕ) : ℝ) / codedPIRCapacity M N K := by
  rw [CodedPIRScheme.downloadSize_def]
  simp_rw [generalLinearCodedPIRScheme_entropy_A_single]
  rw [← Nat.cast_sum]
  simp_rw [generalGamma_def]
  exact scheme_total_download_real_eq hM hK hKN

/-- `generalLinearCodedPIRScheme` achieves the capacity $\mathcal{C}_{\mathrm{C-PIR}}$
(`Section 5.4`, `Theorem 1`). -/
theorem generalLinearCodedPIRScheme_isCapacityAchieving (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {M N K : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N)
    (G : Matrix (Fin K) (Fin N) F) (hMDS : IsMDSGeneratorMatrix G) :
    (generalLinearCodedPIRScheme F hM hK hKN G hMDS).IsCapacityAchieving := by
  have hL : 1 ≤ (N / Nat.gcd N K) ^ (M - 1) :=
    Nat.one_le_pow _ _ (reduced_n_pos hK (Nat.le_of_lt hKN))
  let sch := (generalLinearCodedPIRScheme F hM hK hKN G hMDS).toCodedPIRScheme
  rw [capacityAchieving_iff_downloadSize_eq sch (two_le_card_field F) (by omega) hK
    (Nat.le_of_lt hKN) hL]
  intro θ
  rw [generalLinearCodedPIRScheme_downloadSize, CodedPIRScheme.subpacketization_def]

/-- Every sub-query matrix rank in `generalLinearCodedPIRScheme` is invariant across seeds. -/
theorem generalLinearCodedPIRScheme_isSubQueryRankInvariant (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {M N K : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hKN : K < N)
    (G : Matrix (Fin K) (Fin N) F) (hMDS : IsMDSGeneratorMatrix G) :
    (generalLinearCodedPIRScheme F hM hK hKN G hMDS).IsSubQueryRankInvariant := by
  intro θ Λ Γ s₁ s₂ _ _
  have hrank : ∀ π : Fin M → Equiv.Perm (Fin ((N / Nat.gcd N K) ^ (M - 1))),
      (subQueryMatrix G (generalGamma N K M) (generalQueryMat F M N K hM hK hKN θ π) Λ Γ).rank =
        (subQueryMatrix G (generalGamma N K M)
          (generalQueryMat F M N K hM hK hKN θ (fun _ ↦ 1)) Λ Γ).rank := fun π ↦ by
    let eRow : (Λ × (Fin K × Fin ((N / Nat.gcd N K) ^ (M - 1)))) ≃
        (Λ × (Fin K × Fin ((N / Nat.gcd N K) ^ (M - 1)))) :=
      { toFun := fun x ↦ (x.1, x.2.1, (π x.1.1).symm x.2.2)
        invFun := fun x ↦ (x.1, x.2.1, π x.1.1 x.2.2)
        left_inv := fun ⟨_, _, _⟩ ↦ by simp
        right_inv := fun ⟨_, _, _⟩ ↦ by simp }
    have hsub : subQueryMatrix G (generalGamma N K M)
          (generalQueryMat F M N K hM hK hKN θ π) Λ Γ =
        (subQueryMatrix G (generalGamma N K M)
          (generalQueryMat F M N K hM hK hKN θ (fun _ ↦ 1)) Λ Γ).submatrix
          eRow (Equiv.refl _) := by
      ext ⟨j, k, r⟩ ⟨i, col⟩
      rw [subQueryMatrix_apply, Matrix.submatrix_apply, subQueryMatrix_apply]
      have heRow : eRow (j, k, r) = (j, k, (π j.1).symm r) := rfl
      rw [heRow]
      dsimp only [Equiv.refl_apply]
      set p := (generalColEquiv N K M i.1).symm col
      have hcol : col = generalColEquiv N K M i.1 p :=
        ((generalColEquiv N K M i.1).apply_symm_apply col).symm
      rw [hcol]
      by_cases hj : j.1 ∈ p.1.1
      · rw [generalQueryMat_apply_of_mem hM hK hKN θ π i.1 j.1 p.1 p.2 r hj,
          generalQueryMat_apply_of_mem hM hK hKN θ (fun _ ↦ 1) i.1 j.1 p.1 p.2
            ((π j.1).symm r) hj,
          queryColTarget_perm hM hK hKN θ π i.1 j.1 p.1.1 hj p.2]
        simp only [Equiv.symm_apply_eq]
      · rw [generalQueryMat_apply_of_notMem hM hK hKN θ π i.1 j.1 p.1 p.2 r hj,
          generalQueryMat_apply_of_notMem hM hK hKN θ (fun _ ↦ 1) i.1 j.1 p.1 p.2
            ((π j.1).symm r) hj]
    rw [hsub, Matrix.rank_submatrix]
  let s₁' : Fin M → Equiv.Perm (Fin ((N / Nat.gcd N K) ^ (M - 1))) := s₁
  let s₂' : Fin M → Equiv.Perm (Fin ((N / Nat.gcd N K) ^ (M - 1))) := s₂
  rw [generalLinearCodedPIRScheme_queryMat_eq]
  exact (hrank s₁').trans (hrank s₂').symm

end SchemeProperties

/-! ### Full Theorem 1 achievability (`Section 2.2`) -/

section Theorem1Achievability

private noncomputable def singleRecordScheme (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {N K : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N)
    (G : Matrix (Fin K) (Fin N) F) (hMDS : IsMDSGeneratorMatrix G) :
    CodedPIRScheme F 1 N K 1 where
  Ω := (Fin 1 → Matrix (Fin K) (Fin 1) (Fin (Fintype.card F))) × Unit
  P := ((PMF.uniformFintype
    (Fin 1 → Matrix (Fin K) (Fin 1) (Fin (Fintype.card F)))).prod
    (PMF.uniformFintype Unit)).toMeasure
  Seed := Unit
  Query := Unit
  Answer := Option (Fin (Fintype.card F))
  G := G
  hMDS := hMDS
  W j ω := Matrix.of fun r c ↦ (Fintype.equivFin F).symm (ω.1 j r c)
  S ω := ω.2
  pS := PMF.uniformFintype Unit
  law_W_S := by
    change ((PMF.uniformFintype _).prod (PMF.uniformFintype Unit)).toMeasure.map
        (fun p ↦ (finMatPiEquiv F p.1, (Equiv.refl Unit) p.2)) = _
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
    exact congrArg PMF.toMeasure (pmf_map_prod_equiv (finMatPiEquiv F) (Equiv.refl Unit))
  que _ _ _ := ()
  ans i _ C_i := if i.1 < K then some (Fintype.equivFin F (C_i 0 0 0)) else none
  correctness θ := by
    let eF := Fintype.equivFin F
    let Γ : Finset (Fin N) :=
      (Finset.univ : Finset (Fin K)).map
        ⟨fun k ↦ ⟨k.1, lt_of_lt_of_le k.2 hKN⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    let eΓ : Fin K ≃ Γ :=
      { toFun := fun k ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 hKN⟩,
          Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
        invFun := fun i ↦ ⟨i.1.1, by
          rcases Finset.mem_map.mp i.2 with ⟨k, _, hk⟩
          have : k.1 = i.1.1 := Fin.mk.inj hk; omega⟩
        left_inv := fun _ ↦ Fin.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
    let decode : ((Fin N → Option (Fin (Fintype.card F))) × (Fin N → Unit) × Unit) →
        Matrix (Fin K) (Fin 1) F :=
      fun t ↦ Matrix.of fun k _ ↦ mdsSolve G eΓ (fun s ↦ (t.1 s.1).elim 0 eF.symm) k
    refine condEntropyBaseQ_eq_zero_of_eq_comp (F := F) Measurable.of_discrete.aemeasurable
      (g := decode) fun ω ↦ ?_
    rcases ω with ⟨w, _⟩; obtain rfl : θ = 0 := Subsingleton.elim θ 0
    ext k c; obtain rfl : c = 0 := Subsingleton.elim c 0
    dsimp only [decode, Matrix.of_apply]
    refine (congrFun (mdsSolve_eq hK hMDS eΓ _ (fun r ↦ eF.symm (w 0 r 0)) fun s ↦ ?_) k).symm
    rcases Finset.mem_map.mp s.2 with ⟨k', _, hk'⟩
    have hk_lt : s.1.1 < K := by have : k'.1 = s.1.1 := Fin.mk.inj hk'; omega
    simp [hk_lt, eF]
  privacy _ θ θ' := by obtain rfl : θ = θ' := Subsingleton.elim θ θ'; rfl

private lemma singleRecordScheme_isCapacityAchieving (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {N K : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N)
    (G : Matrix (Fin K) (Fin N) F) (hMDS : IsMDSGeneratorMatrix G) :
    (singleRecordScheme F hK hKN G hMDS).IsCapacityAchieving := by
  rw [capacityAchieving_iff_downloadSize_eq (singleRecordScheme F hK hKN G hMDS)
    (two_le_card_field F) le_rfl hK hKN le_rfl]
  intro θ
  rw [CodedPIRScheme.downloadSize_def, CodedPIRScheme.subpacketization_def, codedPIRCapacity_def]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, inv_one, div_one, mul_one]
  let eF := Fintype.equivFin F
  let V := Fin 1 → Matrix (Fin K) (Fin 1) F
  have hterm : ∀ i : Fin N,
      entropyBaseQ F ((singleRecordScheme F hK hKN G hMDS).A_rv θ i)
        (singleRecordScheme F hK hKN G hMDS).P = if i.1 < K then (1 : ℝ) else 0 := fun i ↦ by
    by_cases hi : i.1 < K
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
      obtain ⟨k₀, hk₀⟩ := col_ne_zero_entry hK hMDS i
      let f : V →+ F :=
        { toFun := fun w ↦ ∑ r : Fin K, G r i * w 0 r 0
          map_zero' := by
            change (∑ r : Fin K, G r i * (0 : Fin 1 → Matrix (Fin K) (Fin 1) F) 0 r 0) = 0; simp
          map_add' := fun a b ↦ by
            change (∑ r : Fin K, G r i * (a 0 r 0 + b 0 r 0)) = _
            simp_rw [mul_add, Finset.sum_add_distrib] }
      have hsurj : Function.Surjective f := fun y ↦
        ⟨fun _ ↦ Matrix.of fun r _ ↦ if r = k₀ then (G k₀ i)⁻¹ * y else 0, by
          simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.of_apply]
          rw [Finset.sum_eq_single k₀]
          · simp [hk₀]
          · intro r _ hr; simp [hr]
          · intro hk; exact absurd (Finset.mem_univ k₀) hk⟩
      have hcomp : (singleRecordScheme F hK hKN G hMDS).A_rv θ i =
          fun ω ↦ (some ∘ eF) (f (finMatPiEquiv F ω.1)) := by
        funext ω; rcases ω with ⟨w, u⟩
        dsimp only [Function.comp_apply, CodedPIRScheme.A_rv_apply, singleRecordScheme, f]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]; congr 2
      have hP : (singleRecordScheme F hK hKN G hMDS).P =
          ((PMF.uniformFintype _).prod (PMF.uniformFintype Unit)).toMeasure := rfl
      rw [hP]
      exact (entropyBaseQ_of_surj_addMonoidHom (two_le_card_field F) (pow_one _).symm
        (finMatPiEquiv F) (fun _ : Unit ↦ f) (fun _ ↦ hsurj) (some ∘ eF)
        (fun _ _ h ↦ eF.injective (Option.some.inj h)) _ hcomp).trans Nat.cast_one
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
      have hc : ∃ c : (singleRecordScheme F hK hKN G hMDS).Answer,
          (singleRecordScheme F hK hKN G hMDS).A_rv θ i = fun _ ↦ c :=
        ⟨(none : Option (Fin (Fintype.card F))), by
          funext ω; rcases ω with ⟨w, u⟩
          simp [CodedPIRScheme.A_rv_apply, singleRecordScheme, hi]⟩
      rcases hc with ⟨c, hconst⟩
      rw [hconst, entropyBaseQ_def, InformationTheory.shannonEntropyRVReal_const, zero_div]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
  have hbij : (Finset.univ.filter fun i : Fin N ↦ i.1 < K) =
      (Finset.univ : Finset (Fin K)).map
        ⟨fun k ↦ ⟨k.1, lt_of_lt_of_le k.2 hKN⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨k, hk⟩ ↦ by rw [← hk]; exact k.2⟩
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private noncomputable def fullStorageScheme (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {M N : ℕ} (hN : 1 ≤ N) (G : Matrix (Fin N) (Fin N) F) (hMDS : IsMDSGeneratorMatrix G) :
    CodedPIRScheme F M N N 1 where
  Ω := (Fin M → Matrix (Fin N) (Fin 1) (Fin (Fintype.card F))) × Unit
  P := ((PMF.uniformFintype
    (Fin M → Matrix (Fin N) (Fin 1) (Fin (Fintype.card F)))).prod
    (PMF.uniformFintype Unit)).toMeasure
  Seed := Unit
  Query := Unit
  Answer := Fin M → Fin (Fintype.card F)
  G := G
  hMDS := hMDS
  W j ω := Matrix.of fun r c ↦ (Fintype.equivFin F).symm (ω.1 j r c)
  S ω := ω.2
  pS := PMF.uniformFintype Unit
  law_W_S := by
    change ((PMF.uniformFintype _).prod (PMF.uniformFintype Unit)).toMeasure.map
        (fun p ↦ (finMatPiEquiv F p.1, (Equiv.refl Unit) p.2)) = _
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
    exact congrArg PMF.toMeasure (pmf_map_prod_equiv (finMatPiEquiv F) (Equiv.refl Unit))
  que _ _ _ := ()
  ans _ _ C_i j := Fintype.equivFin F (C_i j 0 0)
  correctness θ := by
    let eF := Fintype.equivFin F
    let eΓ : Fin N ≃ (Finset.univ : Finset (Fin N)) :=
      { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩, invFun := fun i ↦ i.1,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let decode : ((Fin N → Fin M → Fin (Fintype.card F)) × (Fin N → Unit) × Unit) →
        Matrix (Fin N) (Fin 1) F :=
      fun t ↦ Matrix.of fun k _ ↦ mdsSolve G eΓ (fun s ↦ eF.symm (t.1 s.1 θ)) k
    refine condEntropyBaseQ_eq_zero_of_eq_comp (F := F) Measurable.of_discrete.aemeasurable
      (g := decode) fun ω ↦ ?_
    rcases ω with ⟨w, _⟩
    ext k c; obtain rfl : c = 0 := Subsingleton.elim c 0
    dsimp only [decode, Matrix.of_apply]
    refine (congrFun (mdsSolve_eq hN hMDS eΓ _ (fun r ↦ eF.symm (w θ r 0)) fun s ↦ ?_) k).symm
    simp [eF]
  privacy _ _ _ := rfl

private lemma fullStorageScheme_isCapacityAchieving (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (G : Matrix (Fin N) (Fin N) F) (hMDS : IsMDSGeneratorMatrix G) :
    (fullStorageScheme (M := M) F hN G hMDS).IsCapacityAchieving := by
  rw [capacityAchieving_iff_downloadSize_eq (fullStorageScheme (M := M) F hN G hMDS)
    (two_le_card_field F) hM hN le_rfl le_rfl]
  intro θ
  rw [CodedPIRScheme.downloadSize_def, CodedPIRScheme.subpacketization_def, codedPIRCapacity_def]
  let eF := Fintype.equivFin F
  let V := Fin M → Matrix (Fin N) (Fin 1) F
  have hterm : ∀ i : Fin N,
      entropyBaseQ F ((fullStorageScheme (M := M) F hN G hMDS).A_rv θ i)
        (fullStorageScheme (M := M) F hN G hMDS).P = (M : ℝ) := fun i ↦ by
    obtain ⟨k₀, hk₀⟩ := col_ne_zero_entry hN hMDS i
    let f : V →+ (Fin M → F) :=
      { toFun := fun w j ↦ ∑ r : Fin N, G r i * w j r 0
        map_zero' := by
          ext j; change (∑ r : Fin N, G r i * (0 : Fin M → Matrix (Fin N) (Fin 1) F) j r 0) = 0
          simp
        map_add' := fun a b ↦ by
          ext j; change (∑ r : Fin N, G r i * (a j r 0 + b j r 0)) = _
          simp_rw [mul_add, Finset.sum_add_distrib, Pi.add_apply] }
    have hsurj : Function.Surjective f := fun y ↦
      ⟨fun j ↦ Matrix.of fun r _ ↦ if r = k₀ then (G k₀ i)⁻¹ * y j else 0, by
        ext j; simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.of_apply]
        rw [Finset.sum_eq_single k₀]
        · simp [hk₀]
        · intro r _ hr; simp [hr]
        · intro hk; exact absurd (Finset.mem_univ k₀) hk⟩
    have hcomp : (fullStorageScheme (M := M) F hN G hMDS).A_rv θ i =
        fun ω ↦ (fun y : Fin M → F ↦ fun j ↦ eF (y j)) (f (finMatPiEquiv F ω.1)) := by
      funext ω; rcases ω with ⟨w, u⟩; funext j
      dsimp only [CodedPIRScheme.A_rv_apply, fullStorageScheme, f]; congr 1
    have hcard : Fintype.card (Fin M → F) = Fintype.card F ^ M := by
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have henc : Function.Injective (fun y : Fin M → F ↦ fun j ↦ eF (y j)) :=
      fun _ _ h ↦ funext fun j ↦ eF.injective (congrFun h j)
    have hP : (fullStorageScheme (M := M) F hN G hMDS).P =
        ((PMF.uniformFintype _).prod (PMF.uniformFintype Unit)).toMeasure := rfl
    rw [hP]
    exact entropyBaseQ_of_surj_addMonoidHom (two_le_card_field F) hcard (finMatPiEquiv F)
      (fun _ : Unit ↦ f) (fun _ ↦ hsurj) _ henc _ hcomp
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  simp [hN0, mul_comm]

/-- **Theorem 1 achievability**: for all $M \ge 1$, $1 \le K \le N$, and any
$[N, K]$ MDS generator matrix `G`, there exist $\tilde{L} \ge 1$ and a coded PIR scheme achieving
the coded PIR capacity $\mathcal{C}_{\mathrm{C-PIR}}$. -/
theorem codedPIR_exists_capacityAchieving (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {M N K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hKN : K ≤ N)
    (G : Matrix (Fin K) (Fin N) F) (hMDS : IsMDSGeneratorMatrix G) :
    ∃ (Ltilde : ℕ) (_ : 1 ≤ Ltilde) (P_sch : CodedPIRScheme F M N K Ltilde),
      P_sch.IsCapacityAchieving := by
  rcases eq_or_lt_of_le hM with rfl | hM2
  · exact ⟨1, le_rfl, singleRecordScheme F hK hKN G hMDS,
      singleRecordScheme_isCapacityAchieving F hK hKN G hMDS⟩
  · rcases eq_or_lt_of_le hKN with rfl | hKN'
    · exact ⟨1, le_rfl, fullStorageScheme (M := M) F hK G hMDS,
        fullStorageScheme_isCapacityAchieving F hM hK G hMDS⟩
    · exact ⟨(N / Nat.gcd N K) ^ (M - 1),
        Nat.one_le_pow _ _ (reduced_n_pos hK (Nat.le_of_lt hKN')),
        (generalLinearCodedPIRScheme F hM2 hK hKN' G hMDS).toCodedPIRScheme,
        generalLinearCodedPIRScheme_isCapacityAchieving F hM2 hK hKN' G hMDS⟩

/-- **Definition 1 and Theorem 1**: for all $M \ge 1$ and
$1 \le K \le N$ admitting an $[N, K]$ MDS generator matrix `G` over `F`, the supremum of PIR
rates over all coded PIR schemes (with $\tilde{L} \ge 1$) equals
$\mathcal{C}_{\mathrm{C-PIR}}$. -/
theorem sSup_pirRate_eq_codedPIRCapacity (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {M N K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hKN : K ≤ N)
    (G : Matrix (Fin K) (Fin N) F) (hMDS : IsMDSGeneratorMatrix G) :
    sSup {r : ℝ | ∃ (Ltilde : ℕ) (_ : 1 ≤ Ltilde)
      (P_sch : CodedPIRScheme F M N K Ltilde) (θ : Fin M), r = P_sch.pirRate θ} =
      codedPIRCapacity M N K := by
  obtain ⟨Ltilde₀, hL₀, P₀, hcap₀⟩ := codedPIR_exists_capacityAchieving F hM hK hKN G hMDS
  let θ₀ : Fin M := ⟨0, hM⟩
  have hmem : codedPIRCapacity M N K ∈
      {r : ℝ | ∃ (Ltilde : ℕ) (_ : 1 ≤ Ltilde)
        (P_sch : CodedPIRScheme F M N K Ltilde) (θ : Fin M), r = P_sch.pirRate θ} :=
    ⟨Ltilde₀, hL₀, P₀, θ₀, (hcap₀ θ₀).symm⟩
  refine le_antisymm ?_ (le_csSup ?_ hmem)
  · refine csSup_le ⟨codedPIRCapacity M N K, hmem⟩ ?_
    rintro r ⟨Ltilde, hL, P_sch, θ, rfl⟩
    exact pirRate_le_codedPIRCapacity P_sch (two_le_card_field F) hM hK hKN hL θ
  · exact ⟨codedPIRCapacity M N K, by
      rintro r ⟨Ltilde, hL, P_sch, θ, rfl⟩
      exact pirRate_le_codedPIRCapacity P_sch (two_le_card_field F) hM hK hKN hL θ⟩

end Theorem1Achievability

end Papers.arxiv_1712_02466
