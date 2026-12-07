module

public import Papers.arxiv_1712_02466.Defs
public import Papers.arxiv_1712_02466.CapacityConverse
public import Papers.arxiv_1712_02466.CapacityIdentities
public import Papers.arxiv_1712_02466.SubsetEntropySymmetry

/-!
# Linear Sub-Query Matrix Rank and Entropy Identities for Coded PIR

Kronecker-product row vectorization identities (`Proposition 1`), sub-query matrix rank bounds,
the conditional entropy-to-rank characterization for linear coded PIR schemes (`Lemma 6`,
Eq. (24)), and sub-query matrix rank identities for linear capacity-achieving coded PIR schemes
(`Proposition 2`, Eqs. (25)–(27)).

## Main declarations

- `vecRow_mul_mul`, `vecRow_add_smul`: Kronecker-product and linearity properties of row-major
  matrix vectorization (`Proposition 1`).
- `subQueryMatrix_rank_le_row_sum`, `subQueryMatrix_rank_col_mono`,
  `subQueryMatrix_rank_col_le_sum`, `subQueryMatrix_rank_single_le_card_rows`,
  `subQueryMatrix_rank_singleton_le_nonzeroRows`: structural rank inequalities for sub-query
  Kronecker block matrices.
- `condEntropyBaseQ_A_subset_eq_expected_rank`, `condEntropyBaseQ_A_subset_eq_rank`: expected-rank
  and seed-invariant rank formulas for conditional answer entropy (`Lemma 6`, Eq. (24)).
- `subQueryMatrix_rank_all_eq_downloadSize`, `subQueryMatrix_rank_theta_all`,
  `subQueryMatrix_rank_compl_all`, `subQueryMatrix_rank_compl_subset`,
  `subQueryMatrix_rank_theta_subset_expected`, `subQueryMatrix_rank_theta_subset`: rank identities
  for linear capacity-achieving coded PIR schemes (`Proposition 2`, Eqs. (25)–(27)).

## Source correspondence

In `SCIS_coded_Scheme.tex` (`arXiv:1712.02466v3`):
- Section 3.2: `vecRow_mul_mul` (`Proposition 1`),
  `vecRow_add_smul` (`Proposition 1`),
  `condEntropyBaseQ_A_subset_eq_rank` (`Lemma 6`, Eq. (24)),
  `subQueryMatrix_rank_theta_all` (`Proposition 2`, Eq. (25)),
  `subQueryMatrix_rank_theta_subset` (`Proposition 2`, Eq. (26)),
  `subQueryMatrix_rank_compl_subset` (`Proposition 2`, Eq. (27)).

## Formalization notes

In `SCIS_coded_Scheme.tex:321-334` (`arXiv:1712.02466v3`), `Proposition 2` (Eq. (26)) derives
$\mathrm{rank}(\tilde{Q}_{\theta,\theta}^{\Gamma}) = \frac{KL}{N}$ by applying `Lemma 5` (Eq. (21))
to $\Lambda = \bar{\theta}$, which requires $M \ge 2$ so that $\bar{\theta}$ is nonempty (see
`README.md` `## Formalization Notes`); `subQueryMatrix_rank_theta_subset_expected` and
`subQueryMatrix_rank_theta_subset` include `hM : 2 ≤ M`.
-/

public section

open scoped Papers.arxiv_1712_02466 BigOperators ENNReal Matrix Kronecker
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_1712_02466

/-! ### Row vectorization and Kronecker identities (`Proposition 1`) -/

section VecRowKronecker

variable {F : Type*} [CommRing F]

/-- Row-major vectorization satisfies $\mathrm{Vec}(A Z B) = \mathrm{Vec}(Z)(A^\top \otimes B)$
(`Proposition 1`). -/
theorem vecRow_mul_mul {m s t n : ℕ} (A : Matrix (Fin m) (Fin s) F)
    (B : Matrix (Fin t) (Fin n) F) (Z : Matrix (Fin s) (Fin t) F) :
    vecRow (A * Z * B) = vecRow Z * (Aᵀ ⊗ₖ B) := by
  ext r p
  rcases p with ⟨i, j⟩
  simp only [vecRow_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  ring

/-- Row-major vectorization is $F$-linear:
$\mathrm{Vec}(k_1 A_1 + k_2 A_2) = k_1 \mathrm{Vec}(A_1) + k_2 \mathrm{Vec}(A_2)$
(`Proposition 1`). -/
theorem vecRow_add_smul {m n : ℕ} (k₁ k₂ : F) (A₁ A₂ : Matrix (Fin m) (Fin n) F) :
    vecRow (k₁ • A₁ + k₂ • A₂) = k₁ • vecRow A₁ + k₂ • vecRow A₂ := by
  ext r p
  simp

end VecRowKronecker

/-! ### Sub-query matrix rank inequalities -/

section SubQueryRankHelpers

variable {F : Type*} [Field F] {M N K Ltilde : ℕ}

private lemma matrix_rank_eq_finrank_range_vecMulLinear {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n F) :
    A.rank = Module.finrank F ↥A.vecMulLinear.range := by
  rw [← Matrix.rank_transpose A, Matrix.rank, Matrix.mulVecLin_transpose]

private lemma finrank_sup_le {V : Type*} [AddCommGroup V] [Module F V]
    (s t : Submodule F V) [FiniteDimensional F ↥s] [FiniteDimensional F ↥t] :
    Module.finrank F ↥(s ⊔ t) ≤ Module.finrank F ↥s + Module.finrank F ↥t := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq s t
  linarith

/-- Subadditivity of `subQueryMatrix` rank under union of record row blocks:
$\mathrm{rank}(\tilde{Q}_{\theta, \Lambda_1 \cup \Lambda_2}^\Gamma) \le
\mathrm{rank}(\tilde{Q}_{\theta, \Lambda_1}^\Gamma) +
\mathrm{rank}(\tilde{Q}_{\theta, \Lambda_2}^\Gamma)$. -/
theorem subQueryMatrix_rank_le_row_sum
    (G : Matrix (Fin K) (Fin N) F) (γ : Fin N → ℕ)
    (Q : ∀ i : Fin N, Fin M → Matrix (Fin Ltilde) (Fin (γ i)) F)
    (Λ₁ Λ₂ : Finset (Fin M)) (Γ : Finset (Fin N)) :
    (subQueryMatrix G γ Q (Λ₁ ∪ Λ₂) Γ).rank ≤
      (subQueryMatrix G γ Q Λ₁ Γ).rank + (subQueryMatrix G γ Q Λ₂ Γ).rank := by
  classical
  let A := subQueryMatrix G γ Q (Λ₁ ∪ Λ₂) Γ
  let A₁ := subQueryMatrix G γ Q Λ₁ Γ
  let A₂ := subQueryMatrix G γ Q Λ₂ Γ
  rw [matrix_rank_eq_finrank_range_vecMulLinear A,
    matrix_rank_eq_finrank_range_vecMulLinear A₁,
    matrix_rank_eq_finrank_range_vecMulLinear A₂]
  have hle : A.vecMulLinear.range ≤ A₁.vecMulLinear.range ⊔ A₂.vecMulLinear.range := by
    rintro y ⟨v, rfl⟩
    have hvec : A.vecMulLinear v =
        ∑ r : ↥(Λ₁ ∪ Λ₂) × (Fin K × Fin Ltilde), v r • A.row r := by
      ext col
      simp [Matrix.vecMul, dotProduct, Matrix.row]
    rw [hvec]
    refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
    rcases r with ⟨⟨j, hj⟩, p⟩
    rcases Finset.mem_union.mp hj with hj₁ | hj₂
    · have hrow : A.row (⟨j, hj⟩, p) = A₁.vecMulLinear (Pi.single (⟨j, hj₁⟩, p) 1) := by
        ext col
        simp [Matrix.row, A, A₁]
      rw [hrow]
      exact Submodule.mem_sup_left ⟨Pi.single (⟨j, hj₁⟩, p) 1, rfl⟩
    · have hrow : A.row (⟨j, hj⟩, p) = A₂.vecMulLinear (Pi.single (⟨j, hj₂⟩, p) 1) := by
        ext col
        simp [Matrix.row, A, A₂]
      rw [hrow]
      exact Submodule.mem_sup_right ⟨Pi.single (⟨j, hj₂⟩, p) 1, rfl⟩
  exact (Submodule.finrank_mono hle).trans (finrank_sup_le _ _)

/-- Monotonicity of `subQueryMatrix` rank with respect to server column subsets. -/
theorem subQueryMatrix_rank_col_mono
    (G : Matrix (Fin K) (Fin N) F) (γ : Fin N → ℕ)
    (Q : ∀ i : Fin N, Fin M → Matrix (Fin Ltilde) (Fin (γ i)) F)
    (Λ : Finset (Fin M)) {Γ₁ Γ₂ : Finset (Fin N)} (hΓ : Γ₁ ⊆ Γ₂) :
    (subQueryMatrix G γ Q Λ Γ₁).rank ≤ (subQueryMatrix G γ Q Λ Γ₂).rank := by
  let A₁ := subQueryMatrix G γ Q Λ Γ₁
  let A₂ := subQueryMatrix G γ Q Λ Γ₂
  rw [matrix_rank_eq_finrank_range_vecMulLinear A₁,
    matrix_rank_eq_finrank_range_vecMulLinear A₂]
  let proj : ((Σ i : ↥Γ₂, Fin (γ i.1)) → F) →ₗ[F] ((Σ i : ↥Γ₁, Fin (γ i.1)) → F) :=
    { toFun := fun y col ↦ y ⟨⟨col.1.1, hΓ col.1.2⟩, col.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomp : A₁.vecMulLinear = proj ∘ₗ A₂.vecMulLinear := by
    ext v col
    simp [proj, Matrix.vecMul, dotProduct, A₁, A₂]
  rw [hcomp, LinearMap.range_comp]
  exact Submodule.finrank_map_le proj _

/-- Subadditivity of `subQueryMatrix` rank under union of server column blocks. -/
theorem subQueryMatrix_rank_col_union_le
    (G : Matrix (Fin K) (Fin N) F) (γ : Fin N → ℕ)
    (Q : ∀ i : Fin N, Fin M → Matrix (Fin Ltilde) (Fin (γ i)) F)
    (Λ : Finset (Fin M)) (Γ₁ Γ₂ : Finset (Fin N)) :
    (subQueryMatrix G γ Q Λ (Γ₁ ∪ Γ₂)).rank ≤
      (subQueryMatrix G γ Q Λ Γ₁).rank + (subQueryMatrix G γ Q Λ Γ₂).rank := by
  classical
  let A := subQueryMatrix G γ Q Λ (Γ₁ ∪ Γ₂)
  let A₁ := subQueryMatrix G γ Q Λ Γ₁
  let A₂ := subQueryMatrix G γ Q Λ Γ₂
  rw [Matrix.rank, Matrix.rank, Matrix.rank]
  have hle : A.mulVecLin.range ≤ A₁.mulVecLin.range ⊔ A₂.mulVecLin.range := by
    rintro y ⟨v, rfl⟩
    have hvec : A.mulVecLin v =
        ∑ col : (Σ i : ↥(Γ₁ ∪ Γ₂), Fin (γ i.1)), v col • A.col col := by
      ext row
      simp only [Matrix.mulVecBilin_apply, Finset.sum_apply, Pi.smul_apply, Matrix.col_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hvec]
    refine Submodule.sum_mem _ fun col _ ↦ Submodule.smul_mem _ _ ?_
    rcases col with ⟨⟨i, hi⟩, u⟩
    rcases Finset.mem_union.mp hi with hi₁ | hi₂
    · have hcol : A.col ⟨⟨i, hi⟩, u⟩ = A₁.mulVecLin (Pi.single ⟨⟨i, hi₁⟩, u⟩ 1) := by
        ext row
        simp [Matrix.col, A, A₁]
      rw [hcol]
      exact Submodule.mem_sup_left ⟨Pi.single ⟨⟨i, hi₁⟩, u⟩ 1, rfl⟩
    · have hcol : A.col ⟨⟨i, hi⟩, u⟩ = A₂.mulVecLin (Pi.single ⟨⟨i, hi₂⟩, u⟩ 1) := by
        ext row
        simp [Matrix.col, A, A₂]
      rw [hcol]
      exact Submodule.mem_sup_right ⟨Pi.single ⟨⟨i, hi₂⟩, u⟩ 1, rfl⟩
  exact (Submodule.finrank_mono hle).trans (finrank_sup_le _ _)

/-- Server-block subadditivity of `subQueryMatrix` rank:
$\mathrm{rank}(\tilde{Q}_{\theta, \Lambda}^\Gamma) \le
\sum_{i \in \Gamma} \mathrm{rank}(\tilde{Q}_{\theta, \Lambda}^{\{i\}})$. -/
theorem subQueryMatrix_rank_col_le_sum
    (G : Matrix (Fin K) (Fin N) F) (γ : Fin N → ℕ)
    (Q : ∀ i : Fin N, Fin M → Matrix (Fin Ltilde) (Fin (γ i)) F)
    (Λ : Finset (Fin M)) (Γ : Finset (Fin N)) :
    (subQueryMatrix G γ Q Λ Γ).rank ≤ ∑ i ∈ Γ, (subQueryMatrix G γ Q Λ {i}).rank := by
  classical
  induction Γ using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Matrix.rank]
    have hbot : (subQueryMatrix G γ Q Λ ∅).mulVecLin.range = ⊥ := by
      rw [eq_bot_iff]
      rintro y ⟨v, rfl⟩
      ext row
      simp [Matrix.mulVec, dotProduct]
    rw [hbot, finrank_bot]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← Finset.singleton_union]
    exact (subQueryMatrix_rank_col_union_le G γ Q Λ {a} s).trans (Nat.add_le_add_left ih _)

/-- Single-record sub-query matrix rank is bounded by the sub-packetization $L = K\tilde{L}$:
$\mathrm{rank}(\tilde{Q}_{\theta, \{\theta\}}^{[N]}) \le K\tilde{L}$. -/
theorem subQueryMatrix_rank_single_le_card_rows
    (G : Matrix (Fin K) (Fin N) F) (γ : Fin N → ℕ)
    (Q : ∀ i : Fin N, Fin M → Matrix (Fin Ltilde) (Fin (γ i)) F)
    (θ : Fin M) :
    (subQueryMatrix G γ Q {θ} Finset.univ).rank ≤ K * Ltilde := by
  have hle := Matrix.rank_le_card_height (subQueryMatrix G γ Q {θ} Finset.univ)
  simpa [Fintype.card_prod, Fintype.card_coe, Finset.card_singleton] using hle

/-- The rank of a single-record, single-server block $\tilde{Q}_{\theta, \{j\}}^{\{i\}}$ is
bounded above by the number of nonzero rows $\mathrm{RN}(Q_{\theta, j}^{(i)})$. -/
theorem subQueryMatrix_rank_singleton_le_nonzeroRows [DecidableEq F]
    (G : Matrix (Fin K) (Fin N) F) (γ : Fin N → ℕ)
    (Q : ∀ i : Fin N, Fin M → Matrix (Fin Ltilde) (Fin (γ i)) F)
    (j : Fin M) (i : Fin N) :
    (subQueryMatrix G γ Q {j} {i}).rank ≤ nonzeroRows (Q i j) := by
  let A := subQueryMatrix G γ Q {j} {i}
  rw [matrix_rank_eq_finrank_range_vecMulLinear A]
  let S : Finset (Fin Ltilde) := Finset.univ.filter fun c : Fin Ltilde ↦ (Q i j).row c ≠ 0
  let f : Fin Ltilde → ((Σ i' : ↥({i} : Finset (Fin N)), Fin (γ i'.1)) → F) :=
    fun c col ↦ Q i j c (col.2.cast (congrArg γ (Finset.mem_singleton.mp col.1.2)))
  have hle : A.vecMulLinear.range ≤ Submodule.span F (Set.range fun c : ↥S ↦ f c.1) := by
    rintro y ⟨v, rfl⟩
    have hvec : A.vecMulLinear v =
        ∑ r : ↥({j} : Finset (Fin M)) × (Fin K × Fin Ltilde),
          v r • A.row r := by
      ext col
      simp [Matrix.vecMul, dotProduct, Matrix.row]
    rw [hvec]
    refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
    rcases r with ⟨⟨j', hj'⟩, ⟨k, c⟩⟩
    have hj_eq : j' = j := Finset.mem_singleton.mp hj'
    have hrow : A.row (⟨j', hj'⟩, (k, c)) = (G k i) • f c := by
      ext ⟨⟨i', hi'⟩, u⟩
      have hi_eq : i' = i := Finset.mem_singleton.mp hi'
      subst hi_eq
      simp [A, f, hj_eq]
    rw [hrow]
    refine Submodule.smul_mem _ _ ?_
    by_cases hc : c ∈ S
    · exact Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩
    · have hc0 : (Q i j).row c = 0 := by simpa [S] using hc
      have hf0 : f c = 0 := by
        ext ⟨⟨i', _⟩, u⟩
        exact congrFun hc0 _
      rw [hf0]
      exact Submodule.zero_mem _
  have hcard : S.card = nonzeroRows (Q i j) := (nonzeroRows_def (Q i j)).symm
  refine (Submodule.finrank_mono hle).trans ?_
  have hfin := finrank_span_le_card (R := F) (Set.range fun c : ↥S ↦ f c.1)
  have htofin : (Set.range fun c : ↥S ↦ f c.1).toFinset.card ≤ S.card := by
    rw [← Fintype.card_coe S]
    simpa [Set.toFinset_range] using Finset.card_image_le (s := (Finset.univ : Finset ↥S))
      (f := fun c : ↥S ↦ f c.1)
  exact hfin.trans (htofin.trans_eq hcard)

end SubQueryRankHelpers

/-! ### Entropy of uniform pushforwards along linear maps (`Lemma 6`) -/

section LinearMapEntropy

private lemma pmfShannonEntropyReal_map_linearMap {F V Y : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup Y] [Module F Y] [Fintype Y]
    (T : V →ₗ[F] Y) :
    InformationTheory.pmfShannonEntropyReal ((PMF.uniformFintype V).map T) =
      (Module.finrank F ↥T.range : ℝ) * Real.log (Fintype.card F) := by
  classical
  have hmap_apply : ∀ y : Y,
      ((PMF.uniformFintype V).map T) y =
        ((Finset.univ.filter fun v : V ↦ T v = y).card : ℝ≥0∞) *
          (Fintype.card V : ℝ≥0∞)⁻¹ := by
    intro y
    rw [PMF.map_apply, tsum_fintype]
    have hitem : ∀ v : V,
        (if y = T v then PMF.uniformFintype V v else 0) =
          if T v = y then (Fintype.card V : ℝ≥0∞)⁻¹ else 0 := by
      intro v
      by_cases hv : T v = y
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv.symm h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hv h), PMF.uniformFintype_apply]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hv),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hv)]
    simp_rw [hitem, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_mul : Fintype.card V = Fintype.card ↥T.range * Fintype.card ↥T.ker := by
    rw [Module.card_eq_pow_finrank (K := F) (V := V),
      Module.card_eq_pow_finrank (K := F) (V := ↥T.range),
      Module.card_eq_pow_finrank (K := F) (V := ↥T.ker), ← pow_add,
      LinearMap.finrank_range_add_finrank_ker T]
  have hker_pos : (0 : ℝ) < (Fintype.card ↥T.ker : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, T.ker.zero_mem⟩⟩)
  have hrange_pos : (0 : ℝ) < (Fintype.card ↥T.range : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, T.range.zero_mem⟩⟩)
  have hval : ∀ y : Y,
      (((PMF.uniformFintype V).map T) y).toReal =
        if y ∈ T.range then (Fintype.card ↥T.range : ℝ)⁻¹ else 0 := by
    intro y
    rw [hmap_apply y, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    by_cases hy : y ∈ T.range
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
      obtain ⟨v₀, hv₀⟩ := hy
      let e : ↥(Finset.univ.filter fun v : V ↦ T v = y) ≃ ↥T.ker :=
        { toFun := fun v ↦ ⟨v.1 - v₀, by
            rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp v.2).2, hv₀, sub_self]⟩
          invFun := fun k ↦ ⟨k.1 + v₀, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by rw [map_add, T.mem_ker.mp k.2, zero_add, hv₀]⟩⟩
          left_inv := fun v ↦ Subtype.ext (sub_add_cancel v.1 v₀)
          right_inv := fun k ↦ Subtype.ext (add_sub_cancel_right k.1 v₀) }
      have hfib : (Finset.univ.filter fun v : V ↦ T v = y).card = Fintype.card ↥T.ker := by
        rw [← Fintype.card_coe (Finset.univ.filter fun v : V ↦ T v = y)]
        exact Fintype.card_congr e
      rw [hfib, hcard_mul, Nat.cast_mul]
      field_simp [hker_pos.ne', hrange_pos.ne']
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]
      have hempty : Finset.univ.filter (fun v : V ↦ T v = y) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v _ hv
        exact hy ⟨v, hv⟩
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
  rw [InformationTheory.pmfShannonEntropyReal_def]
  simp_rw [hval]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Y) (fun y ↦ y ∈ T.range)]
  have hzero : (∑ x ∈ Finset.univ.filter (fun y : Y ↦ ¬y ∈ T.range),
      Real.negMulLog (if x ∈ T.range then (Fintype.card ↥T.range : ℝ)⁻¹ else 0)) = 0 := by
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_filter.mp hy).2), Real.negMulLog_zero]
  have hpos_sum : (∑ x ∈ Finset.univ.filter (fun y : Y ↦ y ∈ T.range),
      Real.negMulLog (if x ∈ T.range then (Fintype.card ↥T.range : ℝ)⁻¹ else 0)) =
      (Fintype.card ↥T.range : ℝ) * Real.negMulLog ((Fintype.card ↥T.range : ℝ)⁻¹) := by
    have hcongr : ∑ x ∈ Finset.univ.filter (fun y : Y ↦ y ∈ T.range),
        Real.negMulLog (if x ∈ T.range then (Fintype.card ↥T.range : ℝ)⁻¹ else 0) =
        ∑ _ ∈ Finset.univ.filter (fun y : Y ↦ y ∈ T.range),
          Real.negMulLog ((Fintype.card ↥T.range : ℝ)⁻¹) :=
      Finset.sum_congr rfl fun y hy ↦ by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_filter.mp hy).2 h)]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 2
    exact (Fintype.card_subtype (fun y : Y ↦ y ∈ T.range)).symm
  rw [hzero, add_zero, hpos_sum, Real.negMulLog, Real.log_inv]
  have hrpow : (Fintype.card ↥T.range : ℝ) = (Fintype.card F : ℝ) ^ Module.finrank F ↥T.range := by
    exact_mod_cast Module.card_eq_pow_finrank (K := F) (V := ↥T.range)
  calc (Fintype.card ↥T.range : ℝ) * (-((Fintype.card ↥T.range : ℝ)⁻¹) *
        -Real.log (Fintype.card ↥T.range : ℝ))
      = ((Fintype.card ↥T.range : ℝ) * (Fintype.card ↥T.range : ℝ)⁻¹) *
          Real.log (Fintype.card ↥T.range : ℝ) := by ring
    _ = 1 * Real.log (Fintype.card ↥T.range : ℝ) := by rw [mul_inv_cancel₀ hrange_pos.ne']
    _ = Real.log ((Fintype.card F : ℝ) ^ Module.finrank F ↥T.range) := by rw [one_mul, hrpow]
    _ = (Module.finrank F ↥T.range : ℝ) * Real.log (Fintype.card F) := Real.log_pow _ _

private lemma pmfShannonEntropyReal_subQuery_affine {F : Type*} [Field F] [Fintype F]
    {M N K Ltilde : ℕ} (G : Matrix (Fin K) (Fin N) F) (γ : Fin N → ℕ)
    (Q : ∀ i : Fin N, Fin M → Matrix (Fin Ltilde) (Fin (γ i)) F)
    (Λ_rows : Finset (Fin M)) (Γ : Finset (Fin N))
    {X : Type*} [Fintype X] (enc : ((Σ i : ↥Γ, Fin (γ i.1)) → F) → X)
    (henc : Function.Injective enc)
    (c₀ : (Σ i : ↥Γ, Fin (γ i.1)) → F) :
    InformationTheory.pmfShannonEntropyReal
      ((PMF.uniformFintype (↥Λ_rows → Matrix (Fin K) (Fin Ltilde) F)).map
        (fun w₂ ↦ enc (fun col ↦ c₀ col +
          ((subQueryMatrix G γ Q Λ_rows Γ).vecMul
            (fun r : ↥Λ_rows × (Fin K × Fin Ltilde) ↦ w₂ r.1 r.2.1 r.2.2)) col))) =
      ((subQueryMatrix G γ Q Λ_rows Γ).rank : ℝ) * Real.log (Fintype.card F) := by
  let eW : (↥Λ_rows → Matrix (Fin K) (Fin Ltilde) F) ≃ₗ[F]
      (↥Λ_rows × (Fin K × Fin Ltilde) → F) :=
    { toFun := fun w₂ r ↦ w₂ r.1 r.2.1 r.2.2
      invFun := fun v j ↦ Matrix.of fun k c ↦ v (j, (k, c))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let A := subQueryMatrix G γ Q Λ_rows Γ
  let T : (↥Λ_rows → Matrix (Fin K) (Fin Ltilde) F) →ₗ[F]
      ((Σ i : ↥Γ, Fin (γ i.1)) → F) :=
    A.vecMulLinear.comp eW.toLinearMap
  let f : ((Σ i : ↥Γ, Fin (γ i.1)) → F) → X := fun y ↦ enc (c₀ + y)
  have hf_inj : Function.Injective f := henc.comp (add_right_injective c₀)
  have hcomp : (fun w₂ ↦ enc (fun col ↦ c₀ col +
      (A.vecMul (fun r : ↥Λ_rows × (Fin K × Fin Ltilde) ↦ w₂ r.1 r.2.1 r.2.2)) col)) =
      f ∘ T := rfl
  rw [hcomp, ← PMF.map_comp,
    InformationTheory.pmfShannonEntropyReal_map_of_injective _ hf_inj,
    pmfShannonEntropyReal_map_linearMap T]
  have hrange : T.range = A.vecMulLinear.range := by
    ext y
    simp only [T, LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨eW w, hw⟩, fun ⟨v, hv⟩ ↦ ⟨eW.symm v, by simpa using hv⟩⟩
  rw [hrange, ← matrix_rank_eq_finrank_range_vecMulLinear A]

end LinearMapEntropy

/-! ### Conditional entropy and sub-query matrix rank (`Lemma 6`) -/

section Lemma6Section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  {M N K Ltilde : ℕ}

private lemma sum_pS_toReal_eq_one {Seed : Type*} [Fintype Seed] (pS : PMF Seed) :
    ∑ s : Seed, (pS s).toReal = 1 := by
  have hsum : ∑ s : Seed, pS s = 1 := by
    have h := pS.tsum_coe
    rwa [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun s _ ↦ PMF.apply_ne_top pS s), hsum, ENNReal.toReal_one]

private lemma eq_of_sum_mul_eq_of_le {Seed : Type*} [Fintype Seed]
    (pS : PMF Seed) (f : Seed → ℝ) (C : ℝ)
    (hsum : ∑ s : Seed, (pS s).toReal * f s = C)
    (hle : ∀ s : Seed, pS s ≠ 0 → f s ≤ C)
    {s₀ : Seed} (hs₀ : pS s₀ ≠ 0) : f s₀ = C := by
  have hp_sum : ∑ s : Seed, (pS s).toReal = 1 := sum_pS_toReal_eq_one pS
  have hzero : ∑ s : Seed, (pS s).toReal * (C - f s) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul, hsum, sub_self]
  have hnonneg : ∀ s ∈ (Finset.univ : Finset Seed), 0 ≤ (pS s).toReal * (C - f s) := by
    intro s _
    by_cases hs : pS s = 0
    · simp [hs]
    · exact mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hle s hs))
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero s₀ (Finset.mem_univ s₀)
  have hpos : (pS s₀).toReal ≠ 0 := (ENNReal.toReal_pos hs₀ (PMF.apply_ne_top pS s₀)).ne'
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left hpos)).symm

private lemma eq_of_sum_mul_eq_of_ge {Seed : Type*} [Fintype Seed]
    (pS : PMF Seed) (f : Seed → ℝ) (C : ℝ)
    (hsum : ∑ s : Seed, (pS s).toReal * f s = C)
    (hge : ∀ s : Seed, pS s ≠ 0 → C ≤ f s)
    {s₀ : Seed} (hs₀ : pS s₀ ≠ 0) : f s₀ = C := by
  have h := eq_of_sum_mul_eq_of_le pS (fun s ↦ -f s) (-C)
    (by simp_rw [mul_neg, Finset.sum_neg_distrib, hsum])
    (fun s hs ↦ neg_le_neg (hge s hs)) hs₀
  linarith

/-- Expected-rank formula for conditional answer entropy in any linear coded PIR scheme
(unconditional on `IsSubQueryRankInvariant`, `IsCapacityAchieving`, or subset nonemptiness):
$$H_q(\mathcal{A}_\theta^\Gamma \mid \mathcal{W}_\Lambda, \mathcal{Q}) =
\sum_{s} \mathbb{P}[\mathcal{S} = s] \,
\mathrm{rank}(\tilde{Q}_{\theta, [M] \setminus \Lambda}^\Gamma(s)).$$ -/
theorem condEntropyBaseQ_A_subset_eq_expected_rank
    (L_sch : LinearCodedPIRScheme F M N K Ltilde)
    (θ : Fin M) (Λ : Finset (Fin M)) (Γ : Finset (Fin N)) :
    condEntropyBaseQ F (fun ω (i : ↥Γ) ↦ L_sch.A_rv θ i.1 ω)
      (fun ω ↦ (fun j : ↥Λ ↦ L_sch.W j.1 ω, L_sch.Q_all ω)) L_sch.P =
      ∑ s : L_sch.Seed, (L_sch.pS s).toReal *
        ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s)
          (Finset.univ \ Λ) Γ).rank : ℝ) := by
  let encA : ∀ i : Fin N, Matrix (Fin 1) (Fin (L_sch.γ i)) F ↪ L_sch.Answer :=
    fun i ↦ Classical.choose (L_sch.ans_linear i)
  have hencA : ∀ (i : Fin N) (ϑ : Fin M) (s : L_sch.Seed)
      (C_i : Fin M → Matrix (Fin 1) (Fin Ltilde) F),
      L_sch.ans i (L_sch.que ϑ s i) C_i =
        encA i (∑ j : Fin M, C_i j * L_sch.queryMat ϑ s i j) :=
    fun i ↦ Classical.choose_spec (L_sch.ans_linear i)
  let encProd : ((Σ i : ↥Γ, Fin (L_sch.γ i.1)) → F) → (↥Γ → L_sch.Answer) :=
    fun y i ↦ encA i.1 (Matrix.of fun (_ : Fin 1) (u : Fin (L_sch.γ i.1)) ↦ y ⟨i, u⟩)
  have hencProd : Function.Injective encProd := by
    intro y₁ y₂ h
    ext ⟨i, u⟩
    have hi := (encA i.1).injective (congrFun h i)
    exact congrArg (fun M : Matrix (Fin 1) (Fin (L_sch.γ i.1)) F ↦ M 0 u) hi
  let c₀ : (↥Λ → Matrix (Fin K) (Fin Ltilde) F) → L_sch.Seed →
      ((Σ i : ↥Γ, Fin (L_sch.γ i.1)) → F) :=
    fun w₁ s col ↦
      ∑ j : ↥Λ, ∑ c : Fin Ltilde,
        (∑ k : Fin K, L_sch.G k col.1.1 * w₁ j k c) *
          L_sch.queryMat θ s col.1.1 j.1 c col.2
  let g : (↥Λ → Matrix (Fin K) (Fin Ltilde) F) → L_sch.Seed →
      (↥(Finset.univ \ Λ) → Matrix (Fin K) (Fin Ltilde) F) → (↥Γ → L_sch.Answer) :=
    fun w₁ s w₂ ↦ encProd (fun col ↦ c₀ w₁ s col +
      ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s) (Finset.univ \ Λ) Γ).vecMul
        (fun r : ↥(Finset.univ \ Λ) × (Fin K × Fin Ltilde) ↦ w₂ r.1 r.2.1 r.2.2)) col)
  have hg_eq : (fun ω (i : ↥Γ) ↦ L_sch.A_rv θ i.1 ω) =
      fun ω ↦ g (fun j : ↥Λ ↦ L_sch.W j.1 ω) (L_sch.S ω)
        (fun j : ↥(Finset.univ \ Λ) ↦ L_sch.W j.1 ω) := by
    funext ω i
    simp only [CodedPIRScheme.A_rv_apply, CodedPIRScheme.Q_rv_apply, hencA, g, encProd]
    congr 1
    ext r u
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, CodedPIRScheme.storedData_apply,
      c₀, Matrix.vecMul, dotProduct, subQueryMatrix_apply, Fintype.sum_prod_type]
    have huniv : (Finset.univ : Finset (Fin M)) = Λ ∪ (Finset.univ \ Λ) :=
      (Finset.union_sdiff_of_subset (Finset.subset_univ Λ)).symm
    have hdisj : Disjoint Λ (Finset.univ \ Λ) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 h1
    calc ∑ j : Fin M,
          ∑ c : Fin Ltilde, (∑ k : Fin K, L_sch.G k i.1 * L_sch.W j ω k c) *
            L_sch.queryMat θ (L_sch.S ω) i.1 j c u
        = ∑ j ∈ Λ ∪ (Finset.univ \ Λ),
            ∑ c : Fin Ltilde, (∑ k : Fin K, L_sch.G k i.1 * L_sch.W j ω k c) *
              L_sch.queryMat θ (L_sch.S ω) i.1 j c u := by rw [← huniv]
      _ = (∑ j ∈ Λ, ∑ c : Fin Ltilde, (∑ k : Fin K, L_sch.G k i.1 * L_sch.W j ω k c) *
            L_sch.queryMat θ (L_sch.S ω) i.1 j c u) +
          (∑ j ∈ (Finset.univ \ Λ),
            ∑ c : Fin Ltilde, (∑ k : Fin K, L_sch.G k i.1 * L_sch.W j ω k c) *
              L_sch.queryMat θ (L_sch.S ω) i.1 j c u) := Finset.sum_union hdisj
      _ = (∑ j : ↥Λ, ∑ c : Fin Ltilde, (∑ k : Fin K, L_sch.G k i.1 * L_sch.W j.1 ω k c) *
            L_sch.queryMat θ (L_sch.S ω) i.1 j.1 c u) +
          (∑ j : ↥(Finset.univ \ Λ), ∑ k : Fin K, ∑ c : Fin Ltilde,
            L_sch.W j.1 ω k c *
              (L_sch.G k i.1 * L_sch.queryMat θ (L_sch.S ω) i.1 j.1 c u)) := by
          congr 1
          · exact (Finset.sum_coe_sort Λ _).symm
          · rw [← Finset.sum_coe_sort (Finset.univ \ Λ)]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
            ring
  rw [hg_eq, condEntropyBaseQ_of_cond_law_W_compl L_sch.toCodedPIRScheme Λ g]
  have hent : ∀ w₁ s,
      InformationTheory.pmfShannonEntropyReal
        ((PMF.uniformFintype (↥(Finset.univ \ Λ) → Matrix (Fin K) (Fin Ltilde) F)).map
          (g w₁ s)) =
        ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s)
          (Finset.univ \ Λ) Γ).rank : ℝ) * Real.log (Fintype.card F) :=
    fun w₁ s ↦ pmfShannonEntropyReal_subQuery_affine L_sch.G L_sch.γ (L_sch.queryMat θ s)
      (Finset.univ \ Λ) Γ encProd hencProd (c₀ w₁ s)
  simp_rw [hent]
  have hlog : Real.log (Fintype.card F) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F))).ne'
  have hcard_pos : (Fintype.card (↥Λ → Matrix (Fin K) (Fin Ltilde) F) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  have hsimp : ∀ s : L_sch.Seed,
      (Fintype.card (↥Λ → Matrix (Fin K) (Fin Ltilde) F) : ℝ) *
        ((Fintype.card (↥Λ → Matrix (Fin K) (Fin Ltilde) F) : ℝ)⁻¹ * (L_sch.pS s).toReal *
          (((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s)
            (Finset.univ \ Λ) Γ).rank : ℝ) * Real.log (Fintype.card F))) =
        (L_sch.pS s).toReal *
          ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s)
            (Finset.univ \ Λ) Γ).rank : ℝ) * Real.log (Fintype.card F) := by
    intro s
    simp only [← mul_assoc]
    rw [mul_inv_cancel₀ hcard_pos, one_mul]
  simp_rw [hsimp, ← Finset.sum_mul, mul_div_cancel_right₀ _ hlog]

/-- **Lemma 6 (Eq. (24))**: Under seed-rank invariance `L_sch.IsSubQueryRankInvariant`,
for any seed `s` with `L_sch.pS s ≠ 0`,
$$H_q(\mathcal{A}_\theta^\Gamma \mid \mathcal{W}_\Lambda, \mathcal{Q}) =
\mathrm{rank}(\tilde{Q}_{\theta, [M] \setminus \Lambda}^\Gamma(s)).$$ -/
theorem condEntropyBaseQ_A_subset_eq_rank
    (L_sch : LinearCodedPIRScheme F M N K Ltilde)
    (hinv : L_sch.IsSubQueryRankInvariant)
    (θ : Fin M) (Λ : Finset (Fin M)) (Γ : Finset (Fin N))
    {s : L_sch.Seed} (hs : L_sch.pS s ≠ 0) :
    condEntropyBaseQ F (fun ω (i : ↥Γ) ↦ L_sch.A_rv θ i.1 ω)
      (fun ω ↦ (fun j : ↥Λ ↦ L_sch.W j.1 ω, L_sch.Q_all ω)) L_sch.P =
      ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s)
        (Finset.univ \ Λ) Γ).rank : ℝ) := by
  rw [condEntropyBaseQ_A_subset_eq_expected_rank L_sch θ Λ Γ]
  have hterm : ∀ s' : L_sch.Seed,
      (L_sch.pS s').toReal *
        ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s') (Finset.univ \ Λ) Γ).rank : ℝ) =
      (L_sch.pS s').toReal *
        ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s) (Finset.univ \ Λ) Γ).rank : ℝ) := by
    intro s'
    by_cases hs' : L_sch.pS s' = 0
    · simp [hs']
    · rw [hinv θ (Finset.univ \ Λ) Γ s' s hs' hs]
  simp_rw [hterm, ← Finset.sum_mul, sum_pS_toReal_eq_one, one_mul]

end Lemma6Section

/-! ### Sub-query rank identities for capacity-achieving schemes (`Proposition 2`) -/

section Proposition2Section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  {M N K Ltilde : ℕ}

private lemma toMeasure_prod_eq {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (q : PMF β) :
    (p.prod q).toMeasure = p.toMeasure.prod q.toMeasure := by
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  rw [(p.prod q).toMeasure_apply_singleton _ (measurableSet_singleton _), PMF.prod_apply,
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    p.toMeasure_apply_singleton _ (measurableSet_singleton _),
    q.toMeasure_apply_singleton _ (measurableSet_singleton _)]

private lemma pmf_map_equiv_uniformFintype {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  ext b
  rw [PMF.map_apply, PMF.uniformFintype_apply, tsum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a ha
    have : e a ≠ b := fun h ↦ ha (by rw [← h, e.symm_apply_apply])
    simp [Ne.symm this]

private lemma condEntropyBaseQ_A_univ_eq_A_all
    (P_sch : CodedPIRScheme F M N K Ltilde) (θ : Fin M)
    {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (V : P_sch.Ω → Y) :
    condEntropyBaseQ F (fun ω (i : ↥(Finset.univ : Finset (Fin N))) ↦ P_sch.A_rv θ i.1 ω)
      V P_sch.P =
      condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω) V P_sch.P := by
  let e : (↥(Finset.univ : Finset (Fin N)) → P_sch.Answer) ≃ᵐ (Fin N → P_sch.Answer) :=
    ⟨{ toFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩
       invFun := fun f i ↦ f i.1
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl },
     Measurable.of_discrete, Measurable.of_discrete⟩
  exact (condEntropyBaseQ_comp_equiv_left F e
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).symm

private lemma capacityAchieving_condEntropyBaseQ_A_all_given_W_sing
    (P_sch : CodedPIRScheme F M N K Ltilde) (hcap : P_sch.IsCapacityAchieving) (θ : Fin M) :
    condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω)
      (fun ω ↦ (fun j : ↥({θ} : Finset (Fin M)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P =
      P_sch.downloadSize θ - P_sch.subpacketization := by
  let eSing : Matrix (Fin K) (Fin Ltilde) F × ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) ≃ᵐ
      (↥({θ} : Finset (Fin M)) → Matrix (Fin K) (Fin Ltilde) F) ×
        ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) :=
    ⟨{ toFun := fun ⟨w, q⟩ ↦ (fun _ ↦ w, q)
       invFun := fun ⟨f, q⟩ ↦ (f ⟨θ, Finset.mem_singleton_self θ⟩, q)
       left_inv := fun _ ↦ rfl
       right_inv := fun ⟨f, q⟩ ↦ Prod.ext (funext fun j ↦ by
         have hj : j = ⟨θ, Finset.mem_singleton_self θ⟩ :=
           Subtype.ext (Finset.mem_singleton.mp j.2)
         rw [hj]) rfl },
     Measurable.of_discrete, Measurable.of_discrete⟩
  have hfnSing : (eSing ∘ fun ω ↦ (P_sch.W θ ω, P_sch.Q_all ω)) =
      fun ω ↦ (fun j : ↥({θ} : Finset (Fin M)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω) := by
    funext ω
    refine Prod.ext (funext fun j ↦ ?_) rfl
    exact congrArg (fun x ↦ P_sch.W x ω) (Finset.mem_singleton.mp j.2).symm
  rw [← hfnSing, condEntropyBaseQ_comp_equiv_right F eSing
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    capacityAchieving_condEntropyBaseQ_A_all_given_W_theta P_sch hcap θ]

/-- For every linear capacity-achieving coded PIR scheme and every active seed `s`
(`L_sch.pS s ≠ 0`), the full sub-query matrix has rank equal to the download size $D(\theta)$
(unconditional on `IsSubQueryRankInvariant`). -/
theorem subQueryMatrix_rank_all_eq_downloadSize
    (L_sch : LinearCodedPIRScheme F M N K Ltilde) (hcap : L_sch.IsCapacityAchieving)
    (θ : Fin M) {s : L_sch.Seed} (hs : L_sch.pS s ≠ 0) :
    ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s)
      Finset.univ Finset.univ).rank : ℝ) = L_sch.downloadSize θ := by
  classical
  have hF : 2 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.one_lt_card
  have hlog_pos : 0 < Real.log (Fintype.card F) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card F))
  let A_all : L_sch.Ω → (Fin N → L_sch.Answer) := fun ω i ↦ L_sch.A_rv θ i ω
  have hcap_ent := capacityAchieving_condEntropyBaseQ_A_all L_sch.toCodedPIRScheme hcap θ
  have hle1 := condEntropyBaseQ_le_entropyBaseQ F hF
    (U := A_all) (V := L_sch.Q_all) (P := L_sch.P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hle2 := entropyBaseQ_pi_le_sum (F := F) hF
    (U := fun (i : Fin N) ω ↦ L_sch.A_rv θ i ω) L_sch.P
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
  rw [← CodedPIRScheme.downloadSize_def] at hle2
  have hent_eq : condEntropyBaseQ F A_all L_sch.Q_all L_sch.P = entropyBaseQ F A_all L_sch.P :=
    le_antisymm hle1 (by linarith)
  have hdl_eq : entropyBaseQ F A_all L_sch.P = L_sch.downloadSize θ := by linarith
  have hrv_eq : InformationTheory.condEntropyRVReal A_all L_sch.Q_all L_sch.P =
      InformationTheory.shannonEntropyRVReal A_all L_sch.P := by
    rw [condEntropyBaseQ_def, entropyBaseQ_def] at hent_eq
    exact (div_left_inj₀ hlog_pos.ne').mp hent_eq
  have hind_Q : A_all ⟂ᵢ[L_sch.P] L_sch.Q_all :=
    (InformationTheory.condEntropyRVReal_eq_shannonEntropyRVReal_iff
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).mp hrv_eq
  have hprod : L_sch.P.map (fun ω ↦ (A_all ω, L_sch.S ω)) =
      (L_sch.P.map A_all).prod (L_sch.P.map L_sch.S) :=
    (indepFun_iff_map_prod_eq_prod_map_map
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).mp
      (hind_Q.comp measurable_id measurable_snd)
  have hmap_S : L_sch.P.map L_sch.S = L_sch.pS.toMeasure := by
    have h := congrArg Measure.snd L_sch.law_W_S
    rwa [Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable, toMeasure_prod_eq, Measure.snd_prod] at h
  let encA : ∀ i : Fin N, Matrix (Fin 1) (Fin (L_sch.γ i)) F ↪ L_sch.Answer :=
    fun i ↦ Classical.choose (L_sch.ans_linear i)
  have hencA : ∀ (i : Fin N) (ϑ : Fin M) (s' : L_sch.Seed)
      (C_i : Fin M → Matrix (Fin 1) (Fin Ltilde) F),
      L_sch.ans i (L_sch.que ϑ s' i) C_i =
        encA i (∑ j : Fin M, C_i j * L_sch.queryMat ϑ s' i j) :=
    fun i ↦ Classical.choose_spec (L_sch.ans_linear i)
  let encProd : ((Σ i : ↥(Finset.univ : Finset (Fin N)), Fin (L_sch.γ i.1)) → F) →
      (Fin N → L_sch.Answer) :=
    fun y i ↦ encA i (Matrix.of fun (_ : Fin 1) (u : Fin (L_sch.γ i)) ↦
      y ⟨⟨i, Finset.mem_univ i⟩, u⟩)
  have hencProd : Function.Injective encProd := by
    intro y₁ y₂ h
    ext ⟨⟨i, _⟩, u⟩
    exact congrArg (fun M : Matrix (Fin 1) (Fin (L_sch.γ i)) F ↦ M 0 u)
      ((encA i).injective (congrFun h i))
  let Φ : L_sch.Seed → (↥(Finset.univ : Finset (Fin M)) → Matrix (Fin K) (Fin Ltilde) F) →
      (Fin N → L_sch.Answer) :=
    fun s' w ↦ encProd (fun col ↦
      ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s')
        Finset.univ Finset.univ).vecMul
        (fun r : ↥(Finset.univ : Finset (Fin M)) × (Fin K × Fin Ltilde) ↦
          w r.1 r.2.1 r.2.2)) col)
  have hA_eq : ∀ ω, A_all ω = Φ (L_sch.S ω) (fun j ↦ L_sch.W j.1 ω) := by
    intro ω
    funext i
    simp only [A_all, CodedPIRScheme.A_rv_apply, CodedPIRScheme.Q_rv_apply, hencA, Φ, encProd]
    congr 1
    ext r u
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, CodedPIRScheme.storedData_apply,
      Matrix.vecMul, dotProduct, subQueryMatrix_apply, Fintype.sum_prod_type]
    rw [← Finset.sum_coe_sort (Finset.univ : Finset (Fin M))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  let eW : (Fin M → Matrix (Fin K) (Fin Ltilde) F) ≃
      (↥(Finset.univ : Finset (Fin M)) → Matrix (Fin K) (Fin Ltilde) F) :=
    { toFun := fun w j ↦ w j.1
      invFun := fun w j ↦ w ⟨j, Finset.mem_univ j⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hlaw_eW : L_sch.P.map (fun ω ↦ (fun j : ↥(Finset.univ : Finset (Fin M)) ↦ L_sch.W j.1 ω,
      L_sch.S ω)) =
      ((PMF.uniformFintype (↥(Finset.univ : Finset (Fin M)) →
        Matrix (Fin K) (Fin Ltilde) F)).prod L_sch.pS).toMeasure := by
    have hcomp : (fun ω ↦ (fun j : ↥(Finset.univ : Finset (Fin M)) ↦ L_sch.W j.1 ω, L_sch.S ω)) =
        (Prod.map eW id) ∘ (fun ω ↦ (fun j ↦ L_sch.W j ω, L_sch.S ω)) := rfl
    rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, L_sch.law_W_S,
      toMeasure_prod_eq, ← Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete,
      Measure.map_id, PMF.toMeasure_map _ _ Measurable.of_discrete,
      pmf_map_equiv_uniformFintype eW, toMeasure_prod_eq]
  have hmap_joint : L_sch.P.map (fun ω ↦ (A_all ω, L_sch.S ω)) =
      (((PMF.uniformFintype (↥(Finset.univ : Finset (Fin M)) →
        Matrix (Fin K) (Fin Ltilde) F)).prod L_sch.pS).map
          (fun p ↦ (Φ p.2 p.1, p.2))).toMeasure := by
    have hcomp : (fun ω ↦ (A_all ω, L_sch.S ω)) =
        (fun p : (↥(Finset.univ : Finset (Fin M)) → Matrix (Fin K) (Fin Ltilde) F) ×
          L_sch.Seed ↦ (Φ p.2 p.1, p.2)) ∘
        (fun ω ↦ (fun j : ↥(Finset.univ : Finset (Fin M)) ↦ L_sch.W j.1 ω, L_sch.S ω)) := by
      funext ω
      exact Prod.ext (hA_eq ω) rfl
    rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hlaw_eW,
      PMF.toMeasure_map _ _ Measurable.of_discrete]
  have hmap_A : L_sch.P.map A_all =
      ((PMF.uniformFintype (↥(Finset.univ : Finset (Fin M)) →
        Matrix (Fin K) (Fin Ltilde) F)).map (Φ s)).toMeasure := by
    refine Measure.ext_of_singleton fun a ↦ ?_
    have hsing := congrArg (fun μ : Measure ((Fin N → L_sch.Answer) × L_sch.Seed) ↦
      μ {(a, s)}) hprod
    rw [hmap_joint, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (a, s)),
      PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm,
      ← Set.singleton_prod_singleton, Measure.prod_prod, hmap_S,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s)] at hsing
    rw [Finset.sum_eq_single s] at hsing
    · have hmul : (L_sch.P.map A_all) {a} * L_sch.pS s =
          ((PMF.uniformFintype (↥(Finset.univ : Finset (Fin M)) →
            Matrix (Fin K) (Fin Ltilde) F)).map (Φ s) a) * L_sch.pS s := by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_mul, ← hsing]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hw : a = Φ s w <;> simp [hw]
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
      exact (ENNReal.mul_left_inj hs (PMF.apply_ne_top L_sch.pS s)).mp hmul
    · intro b _ hb
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hne : (a, s) ≠ (Φ b w, b) := fun h ↦ hb (Prod.mk.inj h).2.symm
      simp [hne]
    · intro hm
      exact (hm (Finset.mem_univ s)).elim
  rw [← hdl_eq, entropyBaseQ_def, InformationTheory.shannonEntropyRVReal_def, hmap_A,
    InformationTheory.shannonEntropyReal_toMeasure]
  have hent_Φ := pmfShannonEntropyReal_subQuery_affine L_sch.G L_sch.γ (L_sch.queryMat θ s)
    Finset.univ Finset.univ encProd hencProd
    (0 : (Σ i : ↥(Finset.univ : Finset (Fin N)), Fin (L_sch.γ i.1)) → F)
  have hΦ_eq : (fun w₂ ↦ encProd (fun col ↦
      (0 : (Σ i : ↥(Finset.univ : Finset (Fin N)), Fin (L_sch.γ i.1)) → F) col +
      ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s) Finset.univ Finset.univ).vecMul
        (fun r : ↥(Finset.univ : Finset (Fin M)) × (Fin K × Fin Ltilde) ↦
          w₂ r.1 r.2.1 r.2.2)) col)) = Φ s := by
    funext w₂
    simp [Φ]
  rw [hΦ_eq] at hent_Φ
  rw [hent_Φ, mul_div_cancel_right₀ _ hlog_pos.ne']

/-- **Proposition 2 (Eq. (25))**: For every linear coded PIR scheme and every active
seed `s` (`L_sch.pS s ≠ 0`), $\mathrm{rank}(\tilde{Q}_{\theta, \{\theta\}}^{[N]}(s)) = L$
(unconditional on `IsCapacityAchieving` and `IsSubQueryRankInvariant`). -/
theorem subQueryMatrix_rank_theta_all
    (L_sch : LinearCodedPIRScheme F M N K Ltilde) (θ : Fin M)
    {s : L_sch.Seed} (hs : L_sch.pS s ≠ 0) :
    (subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s) {θ} Finset.univ).rank =
      L_sch.subpacketization := by
  have hexp := condEntropyBaseQ_A_subset_eq_expected_rank L_sch θ (Finset.univ.erase θ) Finset.univ
  have hsdiff : Finset.univ \ (Finset.univ.erase θ) = ({θ} : Finset (Fin M)) := by
    ext j
    simp
  rw [hsdiff, condEntropyBaseQ_A_univ_eq_A_all L_sch.toCodedPIRScheme θ,
    capacityAchieving_condEntropyBaseQ_A_all_given_W_compl L_sch.toCodedPIRScheme θ] at hexp
  have hle : ∀ s' : L_sch.Seed, L_sch.pS s' ≠ 0 →
      ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s') {θ} Finset.univ).rank : ℝ) ≤
        L_sch.subpacketization := by
    intro s' _
    have hnat := subQueryMatrix_rank_single_le_card_rows L_sch.G L_sch.γ (L_sch.queryMat θ s') θ
    rw [← CodedPIRScheme.subpacketization_def L_sch.toCodedPIRScheme] at hnat
    exact_mod_cast hnat
  have heq := eq_of_sum_mul_eq_of_le L_sch.pS
    (fun s' ↦ ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s') {θ} Finset.univ).rank : ℝ))
    (L_sch.subpacketization : ℝ) hexp.symm hle hs
  exact_mod_cast heq

/-- For any linear capacity-achieving coded PIR scheme and any active seed `s` (`L_sch.pS s ≠ 0`),
$\mathrm{rank}(\tilde{Q}_{\theta, \bar{\theta}}^{[N]}(s)) = D(\theta) - L$
(unconditional on `IsSubQueryRankInvariant`). -/
theorem subQueryMatrix_rank_compl_all
    (L_sch : LinearCodedPIRScheme F M N K Ltilde) (hcap : L_sch.IsCapacityAchieving)
    (θ : Fin M) {s : L_sch.Seed} (hs : L_sch.pS s ≠ 0) :
    ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s)
      (Finset.univ.erase θ) Finset.univ).rank : ℝ) =
      L_sch.downloadSize θ - L_sch.subpacketization := by
  have hexp := condEntropyBaseQ_A_subset_eq_expected_rank L_sch θ {θ} Finset.univ
  have hsdiff : Finset.univ \ ({θ} : Finset (Fin M)) = Finset.univ.erase θ := by
    ext j
    simp
  rw [hsdiff, condEntropyBaseQ_A_univ_eq_A_all L_sch.toCodedPIRScheme θ,
    capacityAchieving_condEntropyBaseQ_A_all_given_W_sing L_sch.toCodedPIRScheme hcap θ] at hexp
  have hge : ∀ s' : L_sch.Seed, L_sch.pS s' ≠ 0 →
      L_sch.downloadSize θ - L_sch.subpacketization ≤
        ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s')
          (Finset.univ.erase θ) Finset.univ).rank : ℝ) := by
    intro s' hs'
    have hunion : ({θ} ∪ Finset.univ.erase θ : Finset (Fin M)) = Finset.univ := by
      ext j
      simp
    have hsub := subQueryMatrix_rank_le_row_sum L_sch.G L_sch.γ (L_sch.queryMat θ s')
      {θ} (Finset.univ.erase θ) Finset.univ
    rw [hunion] at hsub
    have hsub_real : ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s')
        Finset.univ Finset.univ).rank : ℝ) ≤
        ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s') {θ} Finset.univ).rank : ℝ) +
          ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s')
            (Finset.univ.erase θ) Finset.univ).rank : ℝ) := by
      exact_mod_cast hsub
    rw [subQueryMatrix_rank_all_eq_downloadSize L_sch hcap θ hs',
      subQueryMatrix_rank_theta_all L_sch θ hs'] at hsub_real
    linarith
  exact eq_of_sum_mul_eq_of_ge L_sch.pS
    (fun s' ↦ ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s')
      (Finset.univ.erase θ) Finset.univ).rank : ℝ))
    (L_sch.downloadSize θ - L_sch.subpacketization) hexp.symm hge hs

/-- **Proposition 2 (Eq. (27))**: For any linear capacity-achieving coded PIR scheme,
any $K$-server subset $\Gamma \subseteq [N]$ ($|\Gamma| = K$), and any active seed `s`
(`L_sch.pS s ≠ 0`),
$\mathrm{rank}(\tilde{Q}_{\theta, \bar{\theta}}^\Gamma(s)) = D(\theta) - L$
(unconditional on `IsSubQueryRankInvariant`). -/
theorem subQueryMatrix_rank_compl_subset
    (L_sch : LinearCodedPIRScheme F M N K Ltilde) (hcap : L_sch.IsCapacityAchieving)
    (θ : Fin M) {Γ : Finset (Fin N)} (hΓ : Γ.card = K) {s : L_sch.Seed} (hs : L_sch.pS s ≠ 0) :
    ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s)
      (Finset.univ.erase θ) Γ).rank : ℝ) =
      L_sch.downloadSize θ - L_sch.subpacketization := by
  have hexp := condEntropyBaseQ_A_subset_eq_expected_rank L_sch θ {θ} Γ
  have hsdiff : Finset.univ \ ({θ} : Finset (Fin M)) = Finset.univ.erase θ := by
    ext j
    simp
  have hlem6 := capacityAchieving_condEntropyBaseQ_A_subset L_sch.toCodedPIRScheme hcap θ
    (Λ := {θ}) ⟨θ, Finset.mem_singleton_self θ⟩ hΓ
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_singleton_self θ) h),
    capacityAchieving_condEntropyBaseQ_A_all_given_W_sing L_sch.toCodedPIRScheme hcap θ] at hlem6
  rw [hsdiff, hlem6] at hexp
  have hle : ∀ s' : L_sch.Seed, L_sch.pS s' ≠ 0 →
      ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s')
        (Finset.univ.erase θ) Γ).rank : ℝ) ≤
        L_sch.downloadSize θ - L_sch.subpacketization := by
    intro s' hs'
    have hmono : ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s')
        (Finset.univ.erase θ) Γ).rank : ℝ) ≤
        ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s')
          (Finset.univ.erase θ) Finset.univ).rank : ℝ) := by
      exact_mod_cast subQueryMatrix_rank_col_mono L_sch.G L_sch.γ (L_sch.queryMat θ s')
        (Finset.univ.erase θ) (Finset.subset_univ Γ)
    exact hmono.trans_eq (subQueryMatrix_rank_compl_all L_sch hcap θ hs')
  exact eq_of_sum_mul_eq_of_le L_sch.pS
    (fun s' ↦ ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s')
      (Finset.univ.erase θ) Γ).rank : ℝ))
    (L_sch.downloadSize θ - L_sch.subpacketization) hexp.symm hle hs

/-- Expected-rank version of `Proposition 2` (Eq. (26)), unconditional on
`IsSubQueryRankInvariant`: for `2 ≤ M` and $|\Gamma| = K$,
$\sum_s \mathbb{P}[\mathcal{S} = s] \, \mathrm{rank}(\tilde{Q}_{\theta, \{\theta\}}^\Gamma(s))
= \frac{KL}{N}$. -/
theorem subQueryMatrix_rank_theta_subset_expected
    (L_sch : LinearCodedPIRScheme F M N K Ltilde) (hcap : L_sch.IsCapacityAchieving)
    (hM : 2 ≤ M) (θ : Fin M) {Γ : Finset (Fin N)} (hΓ : Γ.card = K) :
    ∑ s : L_sch.Seed, (L_sch.pS s).toReal *
      ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s) {θ} Γ).rank : ℝ) =
      ((K : ℝ) / (N : ℝ)) * (L_sch.subpacketization : ℝ) := by
  have hexp := condEntropyBaseQ_A_subset_eq_expected_rank L_sch θ (Finset.univ.erase θ) Γ
  have hsdiff : Finset.univ \ (Finset.univ.erase θ) = ({θ} : Finset (Fin M)) := by
    ext j
    simp
  have hΛne : (Finset.univ.erase θ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ θ), Finset.card_univ,
      Fintype.card_fin]
    omega
  have hlem6 := capacityAchieving_condEntropyBaseQ_A_subset L_sch.toCodedPIRScheme hcap θ
    hΛne hΓ
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.notMem_erase θ Finset.univ)),
    capacityAchieving_condEntropyBaseQ_A_all_given_W_compl L_sch.toCodedPIRScheme θ] at hlem6
  rw [hsdiff] at hexp
  exact hexp.symm.trans hlem6

/-- **Proposition 2 (Eq. (26))**: Under `L_sch.IsSubQueryRankInvariant`, for `2 ≤ M`,
any $K$-server subset $\Gamma \subseteq [N]$ ($|\Gamma| = K$), and any active seed `s`
(`L_sch.pS s ≠ 0`),
$\mathrm{rank}(\tilde{Q}_{\theta, \{\theta\}}^\Gamma(s)) = \frac{KL}{N}$. -/
theorem subQueryMatrix_rank_theta_subset
    (L_sch : LinearCodedPIRScheme F M N K Ltilde) (hcap : L_sch.IsCapacityAchieving)
    (hinv : L_sch.IsSubQueryRankInvariant) (hM : 2 ≤ M) (θ : Fin M)
    {Γ : Finset (Fin N)} (hΓ : Γ.card = K) {s : L_sch.Seed} (hs : L_sch.pS s ≠ 0) :
    ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s) {θ} Γ).rank : ℝ) =
      ((K : ℝ) / (N : ℝ)) * (L_sch.subpacketization : ℝ) := by
  have hexp := subQueryMatrix_rank_theta_subset_expected L_sch hcap hM θ hΓ
  have hterm : ∀ s' : L_sch.Seed,
      (L_sch.pS s').toReal *
        ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s') {θ} Γ).rank : ℝ) =
      (L_sch.pS s').toReal *
        ((subQueryMatrix L_sch.G L_sch.γ (L_sch.queryMat θ s) {θ} Γ).rank : ℝ) := by
    intro s'
    by_cases hs' : L_sch.pS s' = 0
    · simp [hs']
    · rw [hinv θ {θ} Γ s' s hs' hs]
  simp_rw [hterm, ← Finset.sum_mul, sum_pS_toReal_eq_one, one_mul] at hexp
  exact hexp

end Proposition2Section

end Papers.arxiv_1712_02466
