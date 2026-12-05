module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You Gao, Tao Qian, Vladimir Temlyakov,
   Long-fei Cao, "Aspects of 2D-Adaptive Fourier Decompositions", arXiv:1710.09277,
   https://arxiv.org/abs/1710.09277. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1710_09277.ErrorBounds

/-!
# Statement Discrepancy Witnesses for `arXiv:1710.09277`

This module formalizes compiling counterexamples on genuine carriers for three compiled statement
discrepancies in Gao, Qian, Temlyakov, and Cao, *Aspects of 2D-Adaptive Fourier Decompositions*
(`arXiv:1710.09277`):

1. `erratum_completeVariationClass_preoga_bound`: Section III-B2 (`\label{poganeb}`, eqs. (43)–(46),
   lines 820 & 851–859) claims $\|f_n\| \le N n^{-1/2}$ for Pre-OGA ($t_k \equiv 1$) whenever
   $f \in \mathcal{H}(\tilde{\mathcal{D}}, N)$ lies in the unrestricted complete dictionary
   variation class. On `EuclideanSpace ℂ (Fin 2)` with the unit-circle arc dictionary
   $D = \{((1 - u^2)/(1 + u^2), 2u/(1 + u^2)) : u \in [-1/3, 1/3]\}$ spanning $\mathbb{C}^2$,
   $f = (0, 1) \in \mathcal{H}(\tilde{D}, 1)$ admits an exact Pre-OGA realization with first-step
   remainder norm $4/5 > 1/\sqrt{2}$, showing that the subspace-adapted base-point restriction in
   `preoga_error_bound_subspaceAdapted` is strictly necessary.
2. `erratum_oga_vs_ga_remainder_inner`: Section II-B (line 683) states that for $k > 1$,
   $\langle g_k, u_k \rangle = \langle \tilde{g}_k, e_{a_k} \otimes e_{b_k} \rangle$ between the
   OGA orthogonal remainder $g_k$ and the non-orthogonal GA remainder $\tilde{g}_k$. Over
   non-orthogonal unit atoms $d_0 = (1, 0)$ and $d_1 = (3/5, 4/5)$ in `EuclideanSpace ℂ (Fin 2)`,
   for target $f = (1, 0)$ and selection sequence $\varphi = [d_1, d_0, d_1]$, at index `2` (the
   third step, $k = 3 > 1$), $\langle g_2, \varphi_2 \rangle = 0$ whereas
   $\langle \tilde{g}_2, \varphi_2 \rangle = -48/125 \neq 0$.
3. `erratum_wga_remainder_self_eq`: Section II-B (eq. (15), line 668) prints the WGA remainder
   recurrence with $f_j^\tau$ instead of $f_{j+1}^\tau$ on the left-hand side,
   $f_j^\tau = f_j^\tau - \langle f_j^\tau, \psi_j^\tau \rangle \psi_j^\tau$. In any complex inner
   product space, whenever $\langle f_j, \psi \rangle \neq 0$, this self-referential identity
   forces $\psi = 0$, contradicting $\|\psi\| = 1$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1710_09277

open scoped InnerProductSpace

noncomputable section

/-! ### 1. Complete Dictionary Variation Class Counterexample for Pre-OGA -/

/-- Counterexample showing that membership in the unrestricted complete dictionary variation class
`completeVariationClass D 1` does not suffice for the `1 / Real.sqrt 2` first-step Pre-OGA error
bound without the subspace-adapted base-point restriction of `preoga_error_bound_subspaceAdapted`:
there exist a unit dictionary `D` spanning `EuclideanSpace ℂ (Fin 2)`, an element
`f ∈ completeVariationClass D 1`, and an exact Pre-OGA realization `ψ` (`t_k ≡ 1`) satisfying
`1 / Real.sqrt 2 < ‖orthoRemainder ψ f 1‖`. -/
theorem erratum_completeVariationClass_preoga_bound :
    ∃ (D : Set (EuclideanSpace ℂ (Fin 2))) (f : EuclideanSpace ℂ (Fin 2))
      (ψ : ℕ → EuclideanSpace ℂ (Fin 2)),
      IsUnitDictionary D ∧
      Submodule.span ℂ D = ⊤ ∧
      f ∈ completeVariationClass D 1 ∧
      IsWPreOGARealization D (fun _ ↦ 1) f ψ ∧
      1 / Real.sqrt 2 < ‖orthoRemainder ψ f 1‖ := by
  simpa only [one_add_one_eq_two] using counterexample_completeVariationClass_bound

/-! ### 2. OGA vs. GA Remainder Inner Product Discrepancy -/

private lemma euclidean2_inner_errata (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪x, y⟫_ℂ = star (x 0) * y 0 + star (x 1) * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma starProjection_congr_errata {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {K₁ K₂ : Submodule ℂ H} [K₁.HasOrthogonalProjection]
    [K₂.HasOrthogonalProjection] (h : K₁ = K₂) (x : H) :
    K₁.starProjection x = K₂.starProjection x := by
  subst h
  rfl

/-- Concrete two-dimensional counterexample to the claimed identity between OGA and GA remainder
inner products for $k > 1$: on `EuclideanSpace ℂ (Fin 2)` with non-orthogonal unit vectors
`d₀ = !₂[(1 : ℂ), 0]` and `d₁ = !₂[(3 / 5 : ℂ), 4 / 5]`, target `f = !₂[(1 : ℂ), 0]`, and
selection sequence `φ` starting with `[d₁, d₀, d₁]`, the non-orthogonal GA remainder recurrence
`gaRem (n + 1) = gaRem n - ⟪φ n, gaRem n⟫_ℂ • φ n` and the OGA orthogonal remainder
`orthoRemainder φ f` both satisfy valid greedy selection bounds at steps `0, 1, 2`, yet at index
`2` (third step) `⟪orthoRemainder φ f 2, φ 2⟫_ℂ = 0` while `⟪gaRem 2, φ 2⟫_ℂ = -(48 / 125 : ℂ) ≠ 0`.
-/
theorem erratum_oga_vs_ga_remainder_inner :
    let d₀ : EuclideanSpace ℂ (Fin 2) := !₂[(1 : ℂ), 0]
    let d₁ : EuclideanSpace ℂ (Fin 2) := !₂[(3 / 5 : ℂ), 4 / 5]
    let f : EuclideanSpace ℂ (Fin 2) := !₂[(1 : ℂ), 0]
    let φ : ℕ → EuclideanSpace ℂ (Fin 2) := fun n ↦
      (![d₁, d₀, d₁] : Fin 3 → EuclideanSpace ℂ (Fin 2)) (Fin.ofNat 3 n)
    let gaRem : ℕ → EuclideanSpace ℂ (Fin 2) :=
      Nat.rec f (fun n prev ↦ prev - ⟪φ n, prev⟫_ℂ • φ n)
    ‖d₀‖ = 1 ∧
      ‖d₁‖ = 1 ∧
      ⟪d₀, d₁⟫_ℂ ≠ 0 ∧
      (∀ n, φ n = d₀ ∨ φ n = d₁) ∧
      (3 / 5 : ℝ) * max ‖⟪d₀, gaRem 0⟫_ℂ‖ ‖⟪d₁, gaRem 0⟫_ℂ‖ ≤ ‖⟪φ 0, gaRem 0⟫_ℂ‖ ∧
      1 * max ‖⟪d₀, gaRem 1⟫_ℂ‖ ‖⟪d₁, gaRem 1⟫_ℂ‖ ≤ ‖⟪φ 1, gaRem 1⟫_ℂ‖ ∧
      (3 / 5 : ℝ) * max ‖⟪d₀, orthoRemainder φ f 0⟫_ℂ‖ ‖⟪d₁, orthoRemainder φ f 0⟫_ℂ‖ ≤
        ‖⟪φ 0, orthoRemainder φ f 0⟫_ℂ‖ ∧
      1 * max ‖⟪d₀, orthoRemainder φ f 1⟫_ℂ‖ ‖⟪d₁, orthoRemainder φ f 1⟫_ℂ‖ ≤
        ‖⟪φ 1, orthoRemainder φ f 1⟫_ℂ‖ ∧
      1 * max ‖⟪d₀, orthoRemainder φ f 2⟫_ℂ‖ ‖⟪d₁, orthoRemainder φ f 2⟫_ℂ‖ ≤
        ‖⟪φ 2, orthoRemainder φ f 2⟫_ℂ‖ ∧
      ⟪orthoRemainder φ f 2, φ 2⟫_ℂ = 0 ∧
      ⟪gaRem 2, φ 2⟫_ℂ = -(48 / 125 : ℂ) ∧
      ⟪gaRem 2, φ 2⟫_ℂ ≠ 0 := by
  intro d₀ d₁ f φ gaRem
  have hd₀_norm : ‖d₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [d₀, Fin.sum_univ_two]
  have hd₁_norm : ‖d₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [d₁, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.norm_div, Complex.norm_ofNat]
    rw [show ((3 : ℝ) / 5) ^ 2 + (4 / 5) ^ 2 = 1 ^ 2 by norm_num, Real.sqrt_sq zero_le_one]
  have hd₀d₁_inner : ⟪d₀, d₁⟫_ℂ = 3 / 5 := by
    rw [euclidean2_inner_errata]
    simp [d₀, d₁]
  have hd₀d₁_ne : ⟪d₀, d₁⟫_ℂ ≠ 0 := by
    rw [hd₀d₁_inner]
    norm_num
  have hφ0 : φ 0 = d₁ := rfl
  have hφ1 : φ 1 = d₀ := rfl
  have hφ2 : φ 2 = d₁ := rfl
  have hφ_mem : ∀ n, φ n = d₀ ∨ φ n = d₁ := by
    intro n
    change (![d₁, d₀, d₁] : Fin 3 → EuclideanSpace ℂ (Fin 2)) (Fin.ofNat 3 n) = d₀ ∨
      (![d₁, d₀, d₁] : Fin 3 → EuclideanSpace ℂ (Fin 2)) (Fin.ofNat 3 n) = d₁
    generalize Fin.ofNat 3 n = k
    fin_cases k <;> simp
  have hg0 : gaRem 0 = !₂[(1 : ℂ), 0] := rfl
  have hinner_d₁_g0 : ⟪d₁, gaRem 0⟫_ℂ = 3 / 5 := by
    rw [euclidean2_inner_errata, hg0]
    simp [d₁]
  have hinner_d₀_g0 : ⟪d₀, gaRem 0⟫_ℂ = 1 := by
    rw [euclidean2_inner_errata, hg0]
    simp [d₀]
  have hg1 : gaRem 1 = !₂[(16 / 25 : ℂ), -(12 / 25 : ℂ)] := by
    change gaRem 0 - ⟪φ 0, gaRem 0⟫_ℂ • φ 0 = _
    rw [hφ0, hinner_d₁_g0, hg0]
    ext i
    fin_cases i <;> simp [d₁] <;> norm_num
  have hinner_d₀_g1 : ⟪d₀, gaRem 1⟫_ℂ = 16 / 25 := by
    rw [euclidean2_inner_errata, hg1]
    simp [d₀]
  have hinner_d₁_g1 : ⟪d₁, gaRem 1⟫_ℂ = 0 := by
    rw [euclidean2_inner_errata, hg1]
    simp only [d₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      star_div₀, star_ofNat]
    norm_num
  have hg2 : gaRem 2 = !₂[(0 : ℂ), -(12 / 25 : ℂ)] := by
    change gaRem 1 - ⟪φ 1, gaRem 1⟫_ℂ • φ 1 = _
    rw [hφ1, hinner_d₀_g1, hg1]
    ext i
    fin_cases i <;> simp [d₀]
  have hga0 : (3 / 5 : ℝ) * max ‖⟪d₀, gaRem 0⟫_ℂ‖ ‖⟪d₁, gaRem 0⟫_ℂ‖ ≤ ‖⟪φ 0, gaRem 0⟫_ℂ‖ := by
    rw [hφ0, hinner_d₀_g0, hinner_d₁_g0]
    norm_num
  have hga1 : 1 * max ‖⟪d₀, gaRem 1⟫_ℂ‖ ‖⟪d₁, gaRem 1⟫_ℂ‖ ≤ ‖⟪φ 1, gaRem 1⟫_ℂ‖ := by
    rw [hφ1, hinner_d₀_g1, hinner_d₁_g1]
    norm_num
  have hrem0 : orthoRemainder φ f 0 = gaRem 0 := by
    rw [orthoRemainder_zero]
    rfl
  have hspan1 : prefixSpan φ 1 = ℂ ∙ d₁ := by
    rw [prefixSpan_succ, prefixSpan_zero, hφ0, bot_sup_eq]
  have hcand0 : preOrthogonalCandidate (prefixSpan φ 0) (φ 0) = d₁ := by
    rw [preOrthogonalCandidate_eq_normalize,
      starProjection_congr_errata (prefixSpan_zero φ) (φ 0),
      Submodule.starProjection_bot, zero_apply, sub_zero, hφ0,
      NormedSpace.normalize_eq_self_of_norm_eq_one hd₁_norm]
  have hrem1 : orthoRemainder φ f 1 = !₂[(16 / 25 : ℂ), -(12 / 25 : ℂ)] := by
    have hproj1 : (ℂ ∙ d₁).starProjection f = (3 / 5 : ℂ) • d₁ := by
      rw [Submodule.starProjection_unit_singleton ℂ hd₁_norm f]
      have hinner : ⟪d₁, f⟫_ℂ = 3 / 5 := hinner_d₁_g0
      rw [hinner]
    rw [orthoRemainder_succ, orthoRemainder_zero, hcand0, hproj1]
    ext i
    fin_cases i <;> simp [f, d₁] <;> norm_num
  have hrem1_eq_g1 : orthoRemainder φ f 1 = gaRem 1 := by
    rw [hrem1, hg1]
  have hspan2 : prefixSpan φ 2 = ⊤ := by
    rw [prefixSpan_succ, hspan1, hφ1, eq_top_iff]
    intro x _
    have hx : x = ((5 / 4 : ℂ) * x 1) • d₁ + (x 0 - (3 / 4 : ℂ) * x 1) • d₀ := by
      ext i
      fin_cases i <;> simp [d₀, d₁] <;> ring
    rw [hx]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self d₁))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self d₀))
  have hrem2 : orthoRemainder φ f 2 = 0 := by
    have hortho := orthoRemainder_mem_orthogonal φ f 2
    rw [hspan2] at hortho
    have hself : ⟪orthoRemainder φ f 2, orthoRemainder φ f 2⟫_ℂ = 0 :=
      ((⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))).mem_orthogonal' _).mp hortho _
        Submodule.mem_top
    exact inner_self_eq_zero.mp hself
  have hoga0 :
      (3 / 5 : ℝ) * max ‖⟪d₀, orthoRemainder φ f 0⟫_ℂ‖ ‖⟪d₁, orthoRemainder φ f 0⟫_ℂ‖ ≤
        ‖⟪φ 0, orthoRemainder φ f 0⟫_ℂ‖ := by
    simpa only [hrem0] using hga0
  have hoga1 :
      1 * max ‖⟪d₀, orthoRemainder φ f 1⟫_ℂ‖ ‖⟪d₁, orthoRemainder φ f 1⟫_ℂ‖ ≤
        ‖⟪φ 1, orthoRemainder φ f 1⟫_ℂ‖ := by
    simpa only [hrem1_eq_g1] using hga1
  have hoga2 :
      1 * max ‖⟪d₀, orthoRemainder φ f 2⟫_ℂ‖ ‖⟪d₁, orthoRemainder φ f 2⟫_ℂ‖ ≤
        ‖⟪φ 2, orthoRemainder φ f 2⟫_ℂ‖ := by
    simp [hrem2]
  have hoga_inner2 : ⟪orthoRemainder φ f 2, φ 2⟫_ℂ = 0 := by
    rw [hrem2, inner_zero_left]
  have hga_inner2 : ⟪gaRem 2, φ 2⟫_ℂ = -(48 / 125 : ℂ) := by
    rw [hg2, hφ2, euclidean2_inner_errata]
    simp only [d₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      star_zero, star_neg, star_div₀, star_ofNat]
    norm_num
  have hga_inner2_ne : ⟪gaRem 2, φ 2⟫_ℂ ≠ 0 := by
    rw [hga_inner2]
    norm_num
  exact ⟨hd₀_norm, hd₁_norm, hd₀d₁_ne, hφ_mem, hga0, hga1, hoga0, hoga1, hoga2,
    hoga_inner2, hga_inner2, hga_inner2_ne⟩

/-! ### 3. Self-Referential WGA Remainder Typo -/

/-- Algebraic consequence of the self-referential WGA remainder equation
`f_j = f_j - ⟪f_j, ψ⟫_ℂ • ψ`: in any complex inner product space `H`, if `⟪f_j, ψ⟫_ℂ ≠ 0`, then
`ψ = 0`, contradicting the unit-norm dictionary requirement `‖ψ‖ = 1`. -/
theorem erratum_wga_remainder_self_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {f_j ψ : H}
    (heq : f_j = f_j - ⟪f_j, ψ⟫_ℂ • ψ) (hinner : ⟪f_j, ψ⟫_ℂ ≠ 0) :
    ψ = 0 ∧ ‖ψ‖ ≠ 1 := by
  have hsmul : ⟪f_j, ψ⟫_ℂ • ψ = 0 := by
    rw [← sub_sub_cancel f_j (⟪f_j, ψ⟫_ℂ • ψ), ← heq, sub_self]
  have hψ : ψ = 0 := (smul_eq_zero.mp hsmul).resolve_left hinner
  exact ⟨hψ, by simp [hψ]⟩

end

end Papers.arxiv_1710_09277
