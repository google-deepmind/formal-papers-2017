module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Pedregosa, Rémi Leblond, Simon
   Lacoste-Julien, "Breaking the Nonsmooth Barrier: A Scalable Parallel Method for Composite
   Optimization", arXiv:1707.06468v3, https://arxiv.org/abs/1707.06468v3. Original paper copyright
   (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_1707_06468.AsyncSchedule
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Asynchronous Sparse Proximal SAGA Iterates, Measurability, and One-Step Expectations

Formalization of the asynchronous iterates, finite-history factorization, filtration
measurability, integrability, §3.2 Eq. (5) / Appendix C.2 Eq. (53), and one-step conditional
expectation identities for *Breaking the Nonsmooth Barrier: A Scalable Parallel Method for
Composite Optimization* (`arXiv:1707.06468v3`):

* Iterates `asyncReadIterate` (`x̂_t`), `asyncAlphaRead` (`α̂^t`), `asyncGradEst` (`v̂^t_{i_t}`),
  `asyncGradMapping` (`g_t`), and `asyncVirtualIterate` (`x_t`), support preservation
  (`blockProj_asyncGradMapping`), and §3.2 Eq. (5) / Appendix C.2 Eq. (53)
  (`asyncReadIterate_sub_virtualIterate`).
* Finite-range factorization `AsyncHistoryCode`, `asyncHistoryCode`, and `evalAsyncHistory`.
* `ℱ t`-measurability (`asyncReadIterate_measurable`, `asyncAlphaRead_measurable`,
  `asyncVirtualIterate_measurable`, `asyncGradMapping_measurable`), automatic integrability
  (`integrable_comp_asyncPre`, `integrable_comp_asyncPost`), and one-step conditional
  expectation identities (`integral_comp_idx_of_filtration`, `integral_comp_idx_of_finite`,
  `integral_comp_asyncPre_idx_eq`).

## Source correspondence

Read against `arXiv:1707.06468v3`:

* §3.1–3.2 Algorithm 1, Eq. (4):
  `asyncReadIterate`, `asyncAlphaRead`, `asyncGradEst`, `asyncGradMapping`,
  `asyncVirtualIterate`.
* §3.2 Eq. (5) / Appendix C.2 Eq. (53): `asyncReadIterate_sub_virtualIterate`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_1707_06468

/-! ### Asynchronous iterates and §3.2 Eq. (5) / Appendix C.2 Eq. (53) -/

section IterateDefinitions

private def detReadOf {p : ℕ} (γ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin p))
    (xW : ℕ → ℕ → Fin p → Bool)
    (hist : ℕ → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun b ↦
    x₀ b - (γ : ℝ) * ∑ u ∈ Finset.range t, if xW t u b then (hist u).2 b else 0

private def detAlphaOf {n p : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (α₀ : Fin n → EuclideanSpace ℝ (Fin p)) (aS : ℕ → Fin n → Fin p → Option ℕ)
    (hist : ℕ → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    Fin n → EuclideanSpace ℝ (Fin p) :=
  fun i ↦ WithLp.toLp 2 fun b ↦
    if b ∈ gradSupport g i then
      match aS t i b with
      | none => α₀ i b
      | some u => if u < t then g i (hist u).1 b else α₀ i b
    else α₀ i b

private def detGradMapOf {n p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin p)) (α₀ : Fin n → EuclideanSpace ℝ (Fin p))
    (idxs : ℕ → Fin n) (xW : ℕ → ℕ → Fin p → Bool) (aS : ℕ → Fin n → Fin p → Option ℕ)
    (hist : ℕ → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    EuclideanSpace ℝ (Fin p) :=
  let r := detReadOf γ x₀ xW hist t
  let a := detAlphaOf g α₀ aS hist t
  sparseGradMapping P g hBlock γ (idxs t) r (sparseGradEst P g (idxs t) r a)

private def detAsyncPrefix {n p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin p)) (α₀ : Fin n → EuclideanSpace ℝ (Fin p))
    (idxs : ℕ → Fin n) (xW : ℕ → ℕ → Fin p → Bool) (aS : ℕ → Fin n → Fin p → Option ℕ) :
    ℕ → ℕ → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)
  | 0, _ => (x₀, 0)
  | t + 1, u =>
    if u < t then detAsyncPrefix P g hBlock γ x₀ α₀ idxs xW aS t u
    else if u = t then
      let prev := detAsyncPrefix P g hBlock γ x₀ α₀ idxs xW aS t
      (detReadOf γ x₀ xW prev t, detGradMapOf P g hBlock γ x₀ α₀ idxs xW aS prev t)
    else (x₀, 0)

private lemma detAsyncPrefix_mono {n p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin p)) (α₀ : Fin n → EuclideanSpace ℝ (Fin p))
    (idxs : ℕ → Fin n) (xW : ℕ → ℕ → Fin p → Bool) (aS : ℕ → Fin n → Fin p → Option ℕ)
    {t₁ t₂ u : ℕ} (hu : u < t₁) (ht : t₁ ≤ t₂) :
    detAsyncPrefix P g hBlock γ x₀ α₀ idxs xW aS t₁ u =
      detAsyncPrefix P g hBlock γ x₀ α₀ idxs xW aS t₂ u := by
  induction t₂ with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le ht with rfl | hlt
    · rfl
    · have hk : t₁ ≤ k := Nat.lt_succ_iff.1 hlt
      rw [detAsyncPrefix, ite_eq_left (hu.trans_le hk)]; exact ih hk

private lemma detAsyncPrefix_congr {n p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin p)) (α₀ : Fin n → EuclideanSpace ℝ (Fin p))
    {idxs₁ idxs₂ : ℕ → Fin n} {xW₁ xW₂ : ℕ → ℕ → Fin p → Bool}
    {aS₁ aS₂ : ℕ → Fin n → Fin p → Option ℕ} :
    ∀ t : ℕ, (∀ k < t, idxs₁ k = idxs₂ k) →
      (∀ s < t, ∀ v < s, ∀ b, xW₁ s v b = xW₂ s v b) →
      (∀ s < t, ∀ i b, ∀ v < s, aS₁ s i b = some v ↔ aS₂ s i b = some v) →
      ∀ u < t, detAsyncPrefix P g hBlock γ x₀ α₀ idxs₁ xW₁ aS₁ t u =
        detAsyncPrefix P g hBlock γ x₀ α₀ idxs₂ xW₂ aS₂ t u := by
  intro t; induction t with
  | zero => intro _ _ _ u hu; exact absurd hu (Nat.not_lt_zero u)
  | succ m ih =>
    intro hidx hxW haS u hu
    have hprev := ih (fun k hk ↦ hidx k (Nat.lt_succ_of_lt hk))
      (fun s hs v hv b ↦ hxW s (Nat.lt_succ_of_lt hs) v hv b)
      (fun s hs i b v hv ↦ haS s (Nat.lt_succ_of_lt hs) i b v hv)
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hu) with hum | rfl
    · rw [detAsyncPrefix, detAsyncPrefix, ite_eq_left hum, ite_eq_left hum]; exact hprev u hum
    · simp only [detAsyncPrefix, lt_self_iff_false, ↓reduceIte]
      have hr : detReadOf γ x₀ xW₁ (detAsyncPrefix P g hBlock γ x₀ α₀ idxs₁ xW₁ aS₁ u) u =
          detReadOf γ x₀ xW₂ (detAsyncPrefix P g hBlock γ x₀ α₀ idxs₂ xW₂ aS₂ u) u := by
        ext b; simp only [detReadOf, WithLp.ofLp_toLp]; congr 2
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hku : k < u := Finset.mem_range.1 hk
        rw [hxW u (Nat.lt_succ_self u) k hku b, hprev k hku]
      have ha : detAlphaOf g α₀ aS₁ (detAsyncPrefix P g hBlock γ x₀ α₀ idxs₁ xW₁ aS₁ u) u =
          detAlphaOf g α₀ aS₂ (detAsyncPrefix P g hBlock γ x₀ α₀ idxs₂ xW₂ aS₂ u) u := by
        ext i b; simp only [detAlphaOf, WithLp.ofLp_toLp]; split_ifs with hb
        · cases h1 : aS₁ u i b with
          | none =>
            cases h2 : aS₂ u i b with
            | none => rfl
            | some v =>
              by_cases hv : v < u
              · have := (haS u (Nat.lt_succ_self u) i b v hv).2 h2; rw [h1] at this; cases this
              · simp [hv]
          | some v =>
            by_cases hv : v < u
            · rw [(haS u (Nat.lt_succ_self u) i b v hv).1 h1]; simp [hv, hprev v hv]
            · cases h2 : aS₂ u i b with
              | none => simp [hv]
              | some w =>
                by_cases hw : w < u
                · have := (haS u (Nat.lt_succ_self u) i b w hw).2 h2
                  rw [h1] at this; cases this; exact absurd hw hv
                · simp [hv, hw]
        · rfl
      refine Prod.ext hr ?_; dsimp [detGradMapOf]; rw [hr, ha, hidx u (Nat.lt_succ_self u)]

section PublicIterates

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {n p τ : ℕ}
  (sched : AsyncSchedule Ω μ n p τ)
  (P : Finpartition (Finset.univ : Finset (Fin p)))
  (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
  (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal)
  (γ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin p)) (α₀ : Fin n → EuclideanSpace ℝ (Fin p))

private def schedPrefix (ω : Ω) (t u : ℕ) :
    EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) :=
  detAsyncPrefix P g hBlock γ x₀ α₀
    (fun k ↦ sched.idx k ω) (sched.xWritten ω) (sched.alphaSrc ω) t u

/-- Inconsistent parameter vector read `x̂_t` at step `t` under schedule `sched`. -/
def asyncReadIterate (ω : Ω) (t : ℕ) : EuclideanSpace ℝ (Fin p) :=
  detReadOf γ x₀ (sched.xWritten ω) (schedPrefix sched P g hBlock γ x₀ α₀ ω t) t

/-- Inconsistent memory table `α̂^t` read at step `t` under schedule `sched`. -/
def asyncAlphaRead (ω : Ω) (t : ℕ) : Fin n → EuclideanSpace ℝ (Fin p) :=
  detAlphaOf g α₀ (sched.alphaSrc ω) (schedPrefix sched P g hBlock γ x₀ α₀ ω t) t

/-- Sparse asynchronous gradient estimator `v̂^t_{i_t}` at step `t`. -/
def asyncGradEst (ω : Ω) (t : ℕ) : EuclideanSpace ℝ (Fin p) :=
  sparseGradEst P g (sched.idx t ω)
    (asyncReadIterate sched P g hBlock γ x₀ α₀ ω t)
    (asyncAlphaRead sched P g hBlock γ x₀ α₀ ω t)

/-- Defining formula for `asyncGradEst`. -/
theorem asyncGradEst_def (ω : Ω) (t : ℕ) :
    asyncGradEst sched P g hBlock γ x₀ α₀ ω t =
      sparseGradEst P g (sched.idx t ω)
        (asyncReadIterate sched P g hBlock γ x₀ α₀ ω t)
        (asyncAlphaRead sched P g hBlock γ x₀ α₀ ω t) := (rfl)

/-- Applied formula for `asyncGradEst`. -/
theorem asyncGradEst_apply (ω : Ω) (t : ℕ) :
    asyncGradEst sched P g hBlock γ x₀ α₀ ω t =
      sparseGradEst P g (sched.idx t ω)
        (asyncReadIterate sched P g hBlock γ x₀ α₀ ω t)
        (asyncAlphaRead sched P g hBlock γ x₀ α₀ ω t) := (rfl)

/-- Asynchronous sparse proximal gradient mapping `g_t := g(x̂_t, v̂^t_{i_t}, i_t)` at step `t`.
-/
def asyncGradMapping (ω : Ω) (t : ℕ) : EuclideanSpace ℝ (Fin p) :=
  sparseGradMapping P g hBlock γ (sched.idx t ω)
    (asyncReadIterate sched P g hBlock γ x₀ α₀ ω t)
    (asyncGradEst sched P g hBlock γ x₀ α₀ ω t)

/-- Defining formula for `asyncGradMapping`. -/
theorem asyncGradMapping_def (ω : Ω) (t : ℕ) :
    asyncGradMapping sched P g hBlock γ x₀ α₀ ω t =
      sparseGradMapping P g hBlock γ (sched.idx t ω)
        (asyncReadIterate sched P g hBlock γ x₀ α₀ ω t)
        (asyncGradEst sched P g hBlock γ x₀ α₀ ω t) := (rfl)

/-- Applied formula for `asyncGradMapping`. -/
theorem asyncGradMapping_apply (ω : Ω) (t : ℕ) :
    asyncGradMapping sched P g hBlock γ x₀ α₀ ω t =
      sparseGradMapping P g hBlock γ (sched.idx t ω)
        (asyncReadIterate sched P g hBlock γ x₀ α₀ ω t)
        (asyncGradEst sched P g hBlock γ x₀ α₀ ω t) := (rfl)

private lemma schedPrefix_fst {ω : Ω} {u t : ℕ} (hu : u < t) :
    (schedPrefix sched P g hBlock γ x₀ α₀ ω t u).1 =
      asyncReadIterate sched P g hBlock γ x₀ α₀ ω u := by
  have h1 := detAsyncPrefix_mono P g hBlock γ x₀ α₀
    (fun k ↦ sched.idx k ω) (sched.xWritten ω) (sched.alphaSrc ω)
    (Nat.lt_succ_self u) (Nat.succ_le_of_lt hu)
  change (detAsyncPrefix P g hBlock γ x₀ α₀ (fun k ↦ sched.idx k ω) (sched.xWritten ω)
    (sched.alphaSrc ω) t u).1 = _
  rw [← h1]; simp only [detAsyncPrefix, lt_self_iff_false, ↓reduceIte]; rfl

private lemma schedPrefix_snd {ω : Ω} {u t : ℕ} (hu : u < t) :
    (schedPrefix sched P g hBlock γ x₀ α₀ ω t u).2 =
      asyncGradMapping sched P g hBlock γ x₀ α₀ ω u := by
  have h1 := detAsyncPrefix_mono P g hBlock γ x₀ α₀
    (fun k ↦ sched.idx k ω) (sched.xWritten ω) (sched.alphaSrc ω)
    (Nat.lt_succ_self u) (Nat.succ_le_of_lt hu)
  change (detAsyncPrefix P g hBlock γ x₀ α₀ (fun k ↦ sched.idx k ω) (sched.xWritten ω)
    (sched.alphaSrc ω) t u).2 = _
  rw [← h1]; simp only [detAsyncPrefix, lt_self_iff_false, ↓reduceIte]; rfl

/-- Initial read iterate `x̂_0 = x₀`. -/
@[simp] theorem asyncReadIterate_zero (ω : Ω) :
    asyncReadIterate sched P g hBlock γ x₀ α₀ ω 0 = x₀ := by
  ext b
  change (detReadOf γ x₀ (sched.xWritten ω) (schedPrefix sched P g hBlock γ x₀ α₀ ω 0) 0) b = x₀ b
  simp [detReadOf]

/-- Coordinate evaluation of `asyncReadIterate` in terms of prior gradient mappings. -/
theorem asyncReadIterate_apply (ω : Ω) (t : ℕ) (b : Fin p) :
    asyncReadIterate sched P g hBlock γ x₀ α₀ ω t b =
      x₀ b - (γ : ℝ) * ∑ u ∈ Finset.range t,
        if sched.xWritten ω t u b then asyncGradMapping sched P g hBlock γ x₀ α₀ ω u b else 0 := by
  change (detReadOf γ x₀ (sched.xWritten ω) (schedPrefix sched P g hBlock γ x₀ α₀ ω t) t) b = _
  dsimp only [detReadOf]; congr 2; refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [schedPrefix_snd sched P g hBlock γ x₀ α₀ (Finset.mem_range.1 hu)]

/-- Defining formula for `asyncReadIterate`. -/
theorem asyncReadIterate_def (ω : Ω) (t : ℕ) :
    asyncReadIterate sched P g hBlock γ x₀ α₀ ω t =
      WithLp.toLp 2 fun b ↦ x₀ b - (γ : ℝ) * ∑ u ∈ Finset.range t,
        if sched.xWritten ω t u b then asyncGradMapping sched P g hBlock γ x₀ α₀ ω u b else 0 := by
  ext b; exact asyncReadIterate_apply sched P g hBlock γ x₀ α₀ ω t b

/-- Coordinate evaluation of `asyncAlphaRead` in terms of prior read iterates. -/
theorem asyncAlphaRead_apply (ω : Ω) (t : ℕ) (i : Fin n) (b : Fin p) :
    asyncAlphaRead sched P g hBlock γ x₀ α₀ ω t i b =
      if b ∈ gradSupport g i then
        match sched.alphaSrc ω t i b with
        | none => α₀ i b
        | some u => g i (asyncReadIterate sched P g hBlock γ x₀ α₀ ω u) b
      else α₀ i b := by
  change (detAlphaOf g α₀ (sched.alphaSrc ω) (schedPrefix sched P g hBlock γ x₀ α₀ ω t) t i) b = _
  dsimp only [detAlphaOf]; split_ifs with hb
  · cases hsrc : sched.alphaSrc ω t i b with
    | none => rfl
    | some u =>
      have hu : u < t := sched.alphaSrc_lt ω t i b u hsrc
      dsimp only; rw [ite_eq_left hu]
      exact congrArg (fun z ↦ g i z b) (schedPrefix_fst sched P g hBlock γ x₀ α₀ hu)
  · rfl

/-- Defining formula for `asyncAlphaRead`. -/
theorem asyncAlphaRead_def (ω : Ω) (t : ℕ) :
    asyncAlphaRead sched P g hBlock γ x₀ α₀ ω t =
      fun i ↦ WithLp.toLp 2 fun b ↦
        if b ∈ gradSupport g i then
          match sched.alphaSrc ω t i b with
          | none => α₀ i b
          | some u => g i (asyncReadIterate sched P g hBlock γ x₀ α₀ ω u) b
        else α₀ i b := by
  ext i b; exact asyncAlphaRead_apply sched P g hBlock γ x₀ α₀ ω t i b

/-- Virtual iterate `x_t` defined by `x₀` and `x_{t+1} = x_t - γ • g_t`. -/
def asyncVirtualIterate (ω : Ω) : ℕ → EuclideanSpace ℝ (Fin p)
  | 0 => x₀
  | t + 1 => asyncVirtualIterate ω t - (γ : ℝ) • asyncGradMapping sched P g hBlock γ x₀ α₀ ω t

/-- Defining formula for `asyncVirtualIterate`. -/
theorem asyncVirtualIterate_def (ω : Ω) (t : ℕ) :
    asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω t =
      Nat.casesOn t x₀ fun m ↦
        asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω m -
          (γ : ℝ) • asyncGradMapping sched P g hBlock γ x₀ α₀ ω m := by
  cases t <;> rfl

/-- Initial virtual iterate `x_0 = x₀`. -/
@[simp] theorem asyncVirtualIterate_zero (ω : Ω) :
    asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω 0 = x₀ := (rfl)

/-- Recursive update of `asyncVirtualIterate` at `t + 1`. -/
@[simp] theorem asyncVirtualIterate_succ (ω : Ω) (t : ℕ) :
    asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω (t + 1) =
      asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω t -
        (γ : ℝ) • asyncGradMapping sched P g hBlock γ x₀ α₀ ω t := (rfl)

/-- Unrolled sum formula `x_t = x₀ - γ • ∑ u < t, g_u`. -/
theorem asyncVirtualIterate_eq_sub_sum (ω : Ω) (t : ℕ) :
    asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω t =
      x₀ - (γ : ℝ) • ∑ u ∈ Finset.range t, asyncGradMapping sched P g hBlock γ x₀ α₀ ω u := by
  induction t with
  | zero => simp
  | succ m ih => rw [asyncVirtualIterate_succ, ih, Finset.sum_range_succ, smul_add]; abel

/-- If `α₀ i` vanishes outside `gradSupport g i`, then `α₀ i` is `extSupport P g i`-sparse. -/
theorem blockProj_extSupport_of_gradSupport
    (hα₀_supp : ∀ i : Fin n, ∀ b : Fin p, b ∉ gradSupport g i → α₀ i b = 0)
    (i : Fin n) : blockProj (extSupport P g i) (α₀ i) = α₀ i := by
  rw [blockProj_eq_self_iff]; intro b hb
  have hmem : b ∈ gradSupport g i := by_contradiction fun hnot ↦ hb (hα₀_supp i b hnot)
  obtain ⟨B, hB, hbB⟩ := P.exists_mem (Finset.mem_univ b)
  exact ⟨B, (mem_extSupport_iff_gradSupport P g i B).2 ⟨hB, b, hbB, hmem⟩, hbB⟩

/-- `asyncAlphaRead` preserves `extSupport`-sparsity of the initial table `α₀`. -/
theorem blockProj_asyncAlphaRead
    (hα₀ : ∀ i : Fin n, blockProj (extSupport P g i) (α₀ i) = α₀ i)
    (ω : Ω) (t : ℕ) (i : Fin n) :
    blockProj (extSupport P g i) (asyncAlphaRead sched P g hBlock γ x₀ α₀ ω t i) =
      asyncAlphaRead sched P g hBlock γ x₀ α₀ ω t i := by
  rw [blockProj_eq_self_iff]; intro b hb; rw [asyncAlphaRead_apply] at hb
  by_cases hmem : b ∈ gradSupport g i
  · obtain ⟨B, hB, hbB⟩ := P.exists_mem (Finset.mem_univ b)
    exact ⟨B, (mem_extSupport_iff_gradSupport P g i B).2 ⟨hB, b, hbB, hmem⟩, hbB⟩
  · simp only [hmem, ↓reduceIte] at hb; exact (blockProj_eq_self_iff.1 (hα₀ i)) b hb

/-- Under `hα₀_supp`, `asyncAlphaRead` is `extSupport P g i`-sparse at all steps `t`. -/
theorem asyncAlphaRead_mem_extSupport
    (hα₀_supp : ∀ i : Fin n, ∀ b : Fin p, b ∉ gradSupport g i → α₀ i b = 0)
    (ω : Ω) (t : ℕ) (i : Fin n) :
    blockProj (extSupport P g i) (asyncAlphaRead sched P g hBlock γ x₀ α₀ ω t i) =
      asyncAlphaRead sched P g hBlock γ x₀ α₀ ω t i :=
  blockProj_asyncAlphaRead sched P g hBlock γ x₀ α₀
    (blockProj_extSupport_of_gradSupport P g α₀ hα₀_supp) ω t i

/-- `asyncGradMapping ... ω t` is supported on `extSupport P g (sched.idx t ω)`. -/
theorem blockProj_asyncGradMapping
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    (hα₀ : ∀ i : Fin n, blockProj (extSupport P g i) (α₀ i) = α₀ i)
    (ω : Ω) (t : ℕ) :
    blockProj (extSupport P g (sched.idx t ω))
        (asyncGradMapping sched P g hBlock γ x₀ α₀ ω t) =
      asyncGradMapping sched P g hBlock γ x₀ α₀ ω t := by
  rw [asyncGradMapping_apply]
  refine blockProj_sparseGradMapping P g hprop hlsc hconv γ _ _ ?_
  rw [asyncGradEst_apply]
  exact blockProj_sparseGradEst P g _ _
    (blockProj_asyncAlphaRead sched P g hBlock γ x₀ α₀ hα₀ ω t _)

/-- **§3.2 Eq. (5) / Appendix C.2 Eq. (53).** Discrepancy between inconsistent read iterate `x̂_t`
and virtual iterate `x_t` expressed as a masked sum over the delay window
`Finset.Ico (t - τ) t`. -/
theorem asyncReadIterate_sub_virtualIterate (ω : Ω) (t : ℕ) :
    asyncReadIterate sched P g hBlock γ x₀ α₀ ω t -
        asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω t =
      (γ : ℝ) • ∑ u ∈ Finset.Ico (t - τ) t,
        coordMask (fun b ↦ !sched.xWritten ω t u b)
          (asyncGradMapping sched P g hBlock γ x₀ α₀ ω u) := by
  ext b
  rw [PiLp.sub_apply, asyncReadIterate_apply, asyncVirtualIterate_eq_sub_sum, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.smul_apply, smul_eq_mul]
  have hsum_eval : ∀ (S : Finset ℕ) (f : ℕ → EuclideanSpace ℝ (Fin p)),
      (∑ u ∈ S, f u) b = ∑ u ∈ S, f u b := fun S f ↦ by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, PiLp.add_apply, ih]
  rw [hsum_eval, hsum_eval]
  have hdiff : ∑ u ∈ Finset.range t,
        (asyncGradMapping sched P g hBlock γ x₀ α₀ ω u b -
          if sched.xWritten ω t u b then asyncGradMapping sched P g hBlock γ x₀ α₀ ω u b else 0) =
      ∑ u ∈ Finset.range t,
        if !sched.xWritten ω t u b then asyncGradMapping sched P g hBlock γ x₀ α₀ ω u b else 0 :=
    Finset.sum_congr rfl fun u _ ↦ by cases sched.xWritten ω t u b <;> simp
  have hsub :
      (x₀ b - (γ : ℝ) * ∑ u ∈ Finset.range t,
          if sched.xWritten ω t u b then asyncGradMapping sched P g hBlock γ x₀ α₀ ω u b else 0) -
        (x₀ b - (γ : ℝ) * ∑ u ∈ Finset.range t,
          asyncGradMapping sched P g hBlock γ x₀ α₀ ω u b) =
        (γ : ℝ) * ∑ u ∈ Finset.range t,
          if !sched.xWritten ω t u b then
            asyncGradMapping sched P g hBlock γ x₀ α₀ ω u b else 0 := by
    rw [← hdiff, Finset.sum_sub_distrib]; ring
  rw [hsub]; congr 1
  have hsplit := (Finset.sum_range_add_sum_Ico
    (fun u ↦ if !sched.xWritten ω t u b then
      asyncGradMapping sched P g hBlock γ x₀ α₀ ω u b else 0) (Nat.sub_le t τ)).symm
  have hzero : ∑ u ∈ Finset.range (t - τ),
      (if !sched.xWritten ω t u b then
        asyncGradMapping sched P g hBlock γ x₀ α₀ ω u b else 0) = 0 :=
    Finset.sum_eq_zero fun u hu ↦ by
      have hle : u + τ + 1 ≤ t := by have := Finset.mem_range.1 hu; omega
      rw [sched.xWritten_of_le ω t u b hle]; simp
  rw [hzero, zero_add] at hsplit; rw [hsplit]
  exact Finset.sum_congr rfl fun u _ ↦ by simp [coordMask_apply]

end PublicIterates

end IterateDefinitions

/-! ### Finite factorization, `ℱ t`-measurability, integrability, and expectation helpers -/

section MeasurabilityAndExpectation

private lemma measurable_pi_m {Ω α β : Type*} (m : MeasurableSpace Ω) [MeasurableSpace β]
    {f : Ω → α → β} (hf : ∀ a, Measurable[m] (fun ω ↦ f ω a)) : Measurable[m] f := by
  let _ : MeasurableSpace Ω := m
  exact measurable_pi_iff.2 hf

private lemma measurable_prodMk_m {Ω α β : Type*} (m : MeasurableSpace Ω) [MeasurableSpace α]
    [MeasurableSpace β] {f : Ω → α} {g : Ω → β} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ (f ω, g ω)) :=
  Measurable.prodMk (m := m) hf hg

private lemma measurable_of_isEmpty {Ω α : Type*} [IsEmpty Ω] (m : MeasurableSpace Ω)
    [MeasurableSpace α] (f : Ω → α) : Measurable[m] f := fun s _ ↦ by
  convert @MeasurableSet.empty Ω m; exact Set.eq_empty_of_isEmpty (f ⁻¹' s)

private lemma integrable_of_finite_factor {Ω D : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [Finite D] [MeasurableSpace D] [MeasurableSingletonClass D]
    {Z : Ω → D} (hZ : Measurable Z) (F : D → ℝ) :
    Integrable (fun ω ↦ F (Z ω)) μ := by
  have : Fintype D := Fintype.ofFinite D
  refine (integrable_const (∑ d : D, ‖F d‖)).mono'
    ((measurable_of_finite F).comp hZ).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  exact Finset.single_le_sum (f := fun d : D ↦ ‖F d‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_univ (Z ω))

/-- Finite-type encoding of the `ℱ t`-measurable execution history up to step `t`. -/
abbrev AsyncHistoryCode (n p t : ℕ) : Type :=
  (Fin t → Fin n) ×
  (Fin (t + 1) → Fin t → Fin p → Bool) ×
  (Fin (t + 1) → Fin n → Fin p → Fin (t + 1))

/-- Encodes an optional step timestamp into `Fin (t + 1)`, mapping `none` or `≥ t` to
`Fin.last t`. -/
def encodeOpt (t : ℕ) : Option ℕ → Fin (t + 1)
  | none => Fin.last t
  | some u => if hu : u < t then ⟨u, Nat.lt_succ_of_lt hu⟩ else Fin.last t

private def decodeOpt (t : ℕ) (c : Fin (t + 1)) : Option ℕ :=
  if _ : c.1 < t then some c.1 else none

private lemma decodeOpt_encodeOpt_iff {t s v : ℕ} (hs : s ≤ t) (hv : v < s) (o : Option ℕ) :
    o = some v ↔ decodeOpt t (encodeOpt t o) = some v := by
  cases o with
  | none => simp [encodeOpt, decodeOpt]
  | some u =>
    dsimp only [encodeOpt, decodeOpt]
    by_cases hut : u < t
    · rw [dite_eq_left hut]; simp [hut]
    · rw [dite_eq_right hut]; simp [show u ≠ v by omega]

private lemma measurable_encodeOpt (t : ℕ) : Measurable (encodeOpt t) := by
  rw [Option.measurable_iff]; exact Measurable.of_discrete

/-- Finite history code extracted from `sched` at step `t` on sample path `ω`. -/
def asyncHistoryCode {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {n p τ : ℕ}
    (sched : AsyncSchedule Ω μ n p τ) (t : ℕ) (ω : Ω) : AsyncHistoryCode n p t :=
  (fun k : Fin t ↦ sched.idx k.1 ω,
   fun s : Fin (t + 1) ↦ fun u : Fin t ↦ fun b : Fin p ↦ sched.xWritten ω s.1 u.1 b,
   fun s : Fin (t + 1) ↦ fun i : Fin n ↦ fun b : Fin p ↦ encodeOpt t (sched.alphaSrc ω s.1 i b))

/-- Defining formula for `asyncHistoryCode`. -/
theorem asyncHistoryCode_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {n p τ : ℕ}
    (sched : AsyncSchedule Ω μ n p τ) (t : ℕ) (ω : Ω) :
    asyncHistoryCode sched t ω =
      (fun k : Fin t ↦ sched.idx k.1 ω,
       fun s : Fin (t + 1) ↦ fun u : Fin t ↦ fun b : Fin p ↦ sched.xWritten ω s.1 u.1 b,
       fun s : Fin (t + 1) ↦ fun i : Fin n ↦ fun b : Fin p ↦
         encodeOpt t (sched.alphaSrc ω s.1 i b)) := (rfl)

/-- `asyncHistoryCode sched t` is `ℱ t`-measurable. -/
theorem asyncHistoryCode_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {n p τ : ℕ} (sched : AsyncSchedule Ω μ n p τ) (t : ℕ) :
    Measurable[sched.ℱ t] (asyncHistoryCode sched t) := by
  refine measurable_prodMk_m (sched.ℱ t) ?_ (measurable_prodMk_m (sched.ℱ t) ?_ ?_)
  · exact measurable_pi_m _ fun k ↦ sched.idx_measurable_filtration k.2
  · exact measurable_pi_m _ fun s ↦ measurable_pi_m _ fun u ↦ measurable_pi_m _ fun b ↦
      (sched.xWritten_measurable s.1 u.1 b).mono (sched.ℱ.mono (Nat.lt_succ_iff.1 s.2)) le_rfl
  · exact measurable_pi_m _ fun s ↦ measurable_pi_m _ fun i ↦ measurable_pi_m _ fun b ↦
      (measurable_encodeOpt t).comp ((sched.alphaSrc_measurable s.1 i b).mono
        (sched.ℱ.mono (Nat.lt_succ_iff.1 s.2)) le_rfl)

private def unpackIdxs {n t : ℕ} (codeIdxs : Fin t → Fin n) (hn : 0 < n) (k : ℕ) : Fin n :=
  if hk : k < t then codeIdxs ⟨k, hk⟩ else ⟨0, hn⟩

private def unpackXW {p t : ℕ} (codeXW : Fin (t + 1) → Fin t → Fin p → Bool)
    (s u : ℕ) (b : Fin p) : Bool :=
  if hs : s < t + 1 then if hu : u < t then codeXW ⟨s, hs⟩ ⟨u, hu⟩ b else false else false

private def unpackAS {n p t : ℕ} (codeAS : Fin (t + 1) → Fin n → Fin p → Fin (t + 1))
    (s : ℕ) (i : Fin n) (b : Fin p) : Option ℕ :=
  if hs : s < t + 1 then decodeOpt t (codeAS ⟨s, hs⟩ i b) else none

/-- Deterministic evaluation of `(x̂_t, α̂^t, x_t)` from an `AsyncHistoryCode`. -/
def evalAsyncHistory {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin p)) (α₀ : Fin n → EuclideanSpace ℝ (Fin p))
    (t : ℕ) (c : AsyncHistoryCode n p t) :
    EuclideanSpace ℝ (Fin p) × (Fin n → EuclideanSpace ℝ (Fin p)) × EuclideanSpace ℝ (Fin p) :=
  let pre := detAsyncPrefix P g hBlock γ x₀ α₀
    (unpackIdxs c.1 hn) (unpackXW c.2.1) (unpackAS c.2.2) t
  (detReadOf γ x₀ (unpackXW c.2.1) pre t,
   detAlphaOf g α₀ (unpackAS c.2.2) pre t,
   x₀ - (γ : ℝ) • ∑ u : Fin t, (pre u.1).2)

/-- Evaluating `evalAsyncHistory` on `asyncHistoryCode sched t ω` recovers
`(x̂_t, α̂^t, x_t)`. -/
theorem evalAsyncHistory_asyncHistoryCode {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {n p τ : ℕ} (hn : 0 < n) (sched : AsyncSchedule Ω μ n p τ)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin p)) (α₀ : Fin n → EuclideanSpace ℝ (Fin p))
    (t : ℕ) (ω : Ω) :
    evalAsyncHistory hn P g hBlock γ x₀ α₀ t (asyncHistoryCode sched t ω) =
      (asyncReadIterate sched P g hBlock γ x₀ α₀ ω t,
       asyncAlphaRead sched P g hBlock γ x₀ α₀ ω t,
       asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω t) := by
  let c := asyncHistoryCode sched t ω
  have hpre : ∀ u < t,
      detAsyncPrefix P g hBlock γ x₀ α₀ (unpackIdxs c.1 hn) (unpackXW c.2.1) (unpackAS c.2.2) t u =
        schedPrefix sched P g hBlock γ x₀ α₀ ω t u :=
    detAsyncPrefix_congr P g hBlock γ x₀ α₀ t
      (fun k hk ↦ by simp [c, asyncHistoryCode, unpackIdxs, hk])
      (fun s hs v hv b ↦ by
        simp [c, asyncHistoryCode, unpackXW, Nat.lt_succ_of_lt hs, hv.trans hs])
      (fun s hs i b v hv ↦ by
        simp only [c, asyncHistoryCode, unpackAS, Nat.lt_succ_of_lt hs, dite_true]
        exact (decodeOpt_encodeOpt_iff hs.le hv _).symm)
  have hr : detReadOf γ x₀ (unpackXW c.2.1)
      (detAsyncPrefix P g hBlock γ x₀ α₀
        (unpackIdxs c.1 hn) (unpackXW c.2.1) (unpackAS c.2.2) t) t =
      asyncReadIterate sched P g hBlock γ x₀ α₀ ω t := by
    ext b; simp only [detReadOf, asyncReadIterate_apply, WithLp.ofLp_toLp]; congr 2
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hut := Finset.mem_range.1 hu
    have hxw : unpackXW c.2.1 t u b = sched.xWritten ω t u b := by
      simp [c, asyncHistoryCode, unpackXW, Nat.lt_succ_self t, hut]
    rw [hxw, hpre u hut, schedPrefix_snd sched P g hBlock γ x₀ α₀ hut]
  have ha : detAlphaOf g α₀ (unpackAS c.2.2)
      (detAsyncPrefix P g hBlock γ x₀ α₀
        (unpackIdxs c.1 hn) (unpackXW c.2.1) (unpackAS c.2.2) t) t =
      asyncAlphaRead sched P g hBlock γ x₀ α₀ ω t := by
    ext i b; simp only [detAlphaOf, asyncAlphaRead_apply, WithLp.ofLp_toLp]; split_ifs with hb
    · have hus : ∀ u, sched.alphaSrc ω t i b = some u → u < t := sched.alphaSrc_lt ω t i b
      have hdec : unpackAS c.2.2 t i b = decodeOpt t (encodeOpt t (sched.alphaSrc ω t i b)) := by
        simp [c, asyncHistoryCode, unpackAS, Nat.lt_succ_self t]
      rw [hdec]
      cases hsrc : sched.alphaSrc ω t i b with
      | none => simp [encodeOpt, decodeOpt]
      | some u =>
        have hut := hus u hsrc
        have hsome : decodeOpt t (encodeOpt t (some u)) = some u :=
          (decodeOpt_encodeOpt_iff (le_refl t) hut (some u)).1 rfl
        rw [hsome]; dsimp only; rw [ite_eq_left hut]
        exact congrArg (fun z ↦ g i z b)
          ((congrArg Prod.fst (hpre u hut)).trans (schedPrefix_fst sched P g hBlock γ x₀ α₀ hut))
    · rfl
  have hx : x₀ - (γ : ℝ) • ∑ u : Fin t,
      (detAsyncPrefix P g hBlock γ x₀ α₀ (unpackIdxs c.1 hn) (unpackXW c.2.1)
        (unpackAS c.2.2) t u.1).2 =
      asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω t := by
    rw [asyncVirtualIterate_eq_sub_sum]; congr 2; rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hpre u.1 u.2, schedPrefix_snd sched P g hBlock γ x₀ α₀ u.2]
  exact Prod.ext hr (Prod.ext ha hx)

/-- General one-step expectation identity for a `ℱ t`-measurable random variable `Z` and any
measurable, integrable family `Φ`. -/
theorem integral_comp_idx_of_filtration
    {Ω α : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {n p τ : ℕ}
    (sched : AsyncSchedule Ω μ n p τ) (t : ℕ)
    [MeasurableSpace α] {Z : Ω → α} (hZ : Measurable[sched.ℱ t] Z)
    {Φ : α → Fin n → ℝ} (hΦ_meas : ∀ i : Fin n, Measurable (fun a ↦ Φ a i))
    (hΦ_int : ∀ i : Fin n, Integrable (fun ω ↦ Φ (Z ω) i) μ) :
    Integrable (fun ω ↦ Φ (Z ω) (sched.idx t ω)) μ ∧
      ∫ ω, Φ (Z ω) (sched.idx t ω) ∂μ =
        ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, Φ (Z ω) i ∂μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty Ω := ⟨fun ω ↦ Fin.elim0 (sched.idx 0 ω)⟩; simp [Measure.eq_zero_of_isEmpty μ]
  · have := sched.isProbabilityMeasure_of_pos hn
    have hZ_amb : Measurable Z := hZ.mono (sched.ℱ.le t) le_rfl
    have hind : ProbabilityTheory.IndepFun Z (sched.idx t) μ :=
      sched.indepFun_idx_of_filtration t hZ
    have hmap : μ.map (fun ω ↦ (Z ω, sched.idx t ω)) =
        (μ.map Z).prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))) := by
      rw [hind.map_prod_eq_prod_map_map hZ_amb.aemeasurable (sched.idx_measurable t).aemeasurable,
        sched.idx_law t]
    have hΨ_meas : Measurable (fun q : α × Fin n ↦ Φ q.1 q.2) := by
      have heq : (fun q : α × Fin n ↦ Φ q.1 q.2) =
          fun q ↦ ∑ i : Fin n, if q.2 = i then Φ q.1 i else 0 := by ext ⟨a, j⟩; simp
      rw [heq]; refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      exact Measurable.ite (measurable_snd (measurableSet_singleton i))
        ((hΦ_meas i).comp measurable_fst) measurable_const
    have hint_ω : Integrable (fun ω ↦ Φ (Z ω) (sched.idx t ω)) μ := by
      refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ ↦ (hΦ_int i).norm)
        (hΨ_meas.comp (hZ_amb.prodMk (sched.idx_measurable t))).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun i : Fin n ↦ ‖Φ (Z ω) i‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (sched.idx t ω))
    have hint_prod : Integrable (fun q : α × Fin n ↦ Φ q.1 q.2)
        ((μ.map Z).prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)))) := by
      rw [← hmap]; exact (integrable_map_measure hΨ_meas.aestronglyMeasurable
        (hZ_amb.prodMk (sched.idx_measurable t)).aemeasurable).2 hint_ω
    have hint_avg : AEStronglyMeasurable (fun a : α ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Φ a i)
        (μ.map Z) :=
      ((measurable_const.mul (Finset.measurable_sum Finset.univ
        fun i _ ↦ hΦ_meas i)).stronglyMeasurable).aestronglyMeasurable
    refine ⟨hint_ω, ?_⟩
    calc ∫ ω, Φ (Z ω) (sched.idx t ω) ∂μ
        = ∫ q, Φ q.1 q.2 ∂(μ.map (fun ω ↦ (Z ω, sched.idx t ω))) :=
          (integral_map (hZ_amb.prodMk (sched.idx_measurable t)).aemeasurable
            hΨ_meas.aestronglyMeasurable).symm
      _ = ∫ q, Φ q.1 q.2
            ∂((μ.map Z).prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)))) := by
          rw [hmap]
      _ = ∫ a, (∫ i : Fin n, Φ a i ∂(ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))))
            ∂(μ.map Z) := integral_prod _ hint_prod
      _ = ∫ a, ((n : ℝ)⁻¹ * ∑ i : Fin n, Φ a i) ∂(μ.map Z) :=
          integral_congr_ae (ae_of_all _ fun a ↦ by
            dsimp only
            rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul])
      _ = ∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, Φ (Z ω) i) ∂μ :=
          integral_map hZ_amb.aemeasurable hint_avg

/-- One-step expectation identity for a finite-valued `ℱ t`-measurable random variable `Z`,
requiring no measurability or integrability hypotheses on `Φ`. -/
theorem integral_comp_idx_of_finite
    {Ω D : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {n p τ : ℕ}
    (sched : AsyncSchedule Ω μ n p τ) (t : ℕ)
    [Finite D] [MeasurableSpace D] [MeasurableSingletonClass D]
    {Z : Ω → D} (hZ : Measurable[sched.ℱ t] Z) (Φ : D → Fin n → ℝ) :
    Integrable (fun ω ↦ Φ (Z ω) (sched.idx t ω)) μ ∧
      ∫ ω, Φ (Z ω) (sched.idx t ω) ∂μ =
        ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, Φ (Z ω) i ∂μ := by
  have := sched.isFiniteMeasure
  exact integral_comp_idx_of_filtration sched t hZ (fun i ↦ measurable_of_finite _)
    (fun i ↦ integrable_of_finite_factor (hZ.mono (sched.ℱ.le t) le_rfl) (fun d ↦ Φ d i))

section IterateMeasurability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {n p τ : ℕ}
  (sched : AsyncSchedule Ω μ n p τ)
  (P : Finpartition (Finset.univ : Finset (Fin p)))
  (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
  (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal)
  (γ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin p)) (α₀ : Fin n → EuclideanSpace ℝ (Fin p))

/-- `asyncReadIterate ... t` is `ℱ t`-measurable. -/
theorem asyncReadIterate_measurable (t : ℕ) :
    Measurable[sched.ℱ t] (fun ω ↦ asyncReadIterate sched P g hBlock γ x₀ α₀ ω t) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty Ω := ⟨fun ω ↦ Fin.elim0 (sched.idx 0 ω)⟩; exact measurable_of_isEmpty _ _
  · have h_eq : (fun ω ↦ asyncReadIterate sched P g hBlock γ x₀ α₀ ω t) =
        (fun c ↦ (evalAsyncHistory hn P g hBlock γ x₀ α₀ t c).1) ∘
          asyncHistoryCode sched t := by
      ext ω b; simp [evalAsyncHistory_asyncHistoryCode]
    rw [h_eq]; exact (measurable_of_finite _).comp (asyncHistoryCode_measurable sched t)

/-- `asyncAlphaRead ... t` is `ℱ t`-measurable. -/
theorem asyncAlphaRead_measurable (t : ℕ) :
    Measurable[sched.ℱ t] (fun ω ↦ asyncAlphaRead sched P g hBlock γ x₀ α₀ ω t) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty Ω := ⟨fun ω ↦ Fin.elim0 (sched.idx 0 ω)⟩; exact measurable_of_isEmpty _ _
  · have h_eq : (fun ω ↦ asyncAlphaRead sched P g hBlock γ x₀ α₀ ω t) =
        (fun c ↦ (evalAsyncHistory hn P g hBlock γ x₀ α₀ t c).2.1) ∘
          asyncHistoryCode sched t := by
      ext ω i b; simp [evalAsyncHistory_asyncHistoryCode]
    rw [h_eq]; exact (measurable_of_finite _).comp (asyncHistoryCode_measurable sched t)

/-- `asyncVirtualIterate ... t` is `ℱ t`-measurable. -/
theorem asyncVirtualIterate_measurable (t : ℕ) :
    Measurable[sched.ℱ t] (fun ω ↦ asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω t) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty Ω := ⟨fun ω ↦ Fin.elim0 (sched.idx 0 ω)⟩; exact measurable_of_isEmpty _ _
  · have h_eq : (fun ω ↦ asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω t) =
        (fun c ↦ (evalAsyncHistory hn P g hBlock γ x₀ α₀ t c).2.2) ∘
          asyncHistoryCode sched t := by
      ext ω b; simp [evalAsyncHistory_asyncHistoryCode]
    rw [h_eq]; exact (measurable_of_finite _).comp (asyncHistoryCode_measurable sched t)

/-- `asyncGradMapping ... t` is `ℱ (t + 1)`-measurable. -/
theorem asyncGradMapping_measurable (t : ℕ) :
    Measurable[sched.ℱ (t + 1)] (fun ω ↦ asyncGradMapping sched P g hBlock γ x₀ α₀ ω t) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty Ω := ⟨fun ω ↦ Fin.elim0 (sched.idx 0 ω)⟩; exact measurable_of_isEmpty _ _
  · let post (ω : Ω) : AsyncHistoryCode n p t × Fin n :=
      (asyncHistoryCode sched t ω, sched.idx t ω)
    have hpost : Measurable[sched.ℱ (t + 1)] post :=
      measurable_prodMk_m (sched.ℱ (t + 1))
        ((asyncHistoryCode_measurable sched t).mono (sched.ℱ.mono (Nat.le_succ t)) le_rfl)
        (sched.idx_adapted_succ t)
    have h_eq : (fun ω ↦ asyncGradMapping sched P g hBlock γ x₀ α₀ ω t) =
        (fun q : AsyncHistoryCode n p t × Fin n ↦
          let pre := evalAsyncHistory hn P g hBlock γ x₀ α₀ t q.1
          sparseGradMapping P g hBlock γ q.2 pre.1
            (sparseGradEst P g q.2 pre.1 pre.2.1)) ∘ post := by
      ext ω b
      simp [post, asyncGradMapping_apply, asyncGradEst_apply, evalAsyncHistory_asyncHistoryCode]
    rw [h_eq]; exact (measurable_of_finite _).comp hpost

/-- Any real-valued function of `(x̂_t, α̂^t, x_t)` is automatically integrable against `μ`. -/
theorem integrable_comp_asyncPre
    (F : EuclideanSpace ℝ (Fin p) → (Fin n → EuclideanSpace ℝ (Fin p)) →
      EuclideanSpace ℝ (Fin p) → ℝ) (t : ℕ) :
    Integrable (fun ω ↦
      F (asyncReadIterate sched P g hBlock γ x₀ α₀ ω t)
        (asyncAlphaRead sched P g hBlock γ x₀ α₀ ω t)
        (asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω t)) μ := by
  have := sched.isFiniteMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty Ω := ⟨fun ω ↦ Fin.elim0 (sched.idx 0 ω)⟩; simp [Measure.eq_zero_of_isEmpty μ]
  · let G : AsyncHistoryCode n p t → ℝ := fun c ↦
      let pre := evalAsyncHistory hn P g hBlock γ x₀ α₀ t c
      F pre.1 pre.2.1 pre.2.2
    have heq : (fun ω ↦ F (asyncReadIterate sched P g hBlock γ x₀ α₀ ω t)
        (asyncAlphaRead sched P g hBlock γ x₀ α₀ ω t)
        (asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω t)) =
        fun ω ↦ G (asyncHistoryCode sched t ω) := by
      ext ω; simp [G, evalAsyncHistory_asyncHistoryCode]
    rw [heq]
    exact integrable_of_finite_factor
      ((asyncHistoryCode_measurable sched t).mono (sched.ℱ.le t) le_rfl) G

/-- Any real-valued function of `(x̂_t, α̂^t, x_t, g_t, i_t)` is integrable against `μ`. -/
theorem integrable_comp_asyncPost
    (F : EuclideanSpace ℝ (Fin p) → (Fin n → EuclideanSpace ℝ (Fin p)) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → Fin n → ℝ) (t : ℕ) :
    Integrable (fun ω ↦
      F (asyncReadIterate sched P g hBlock γ x₀ α₀ ω t)
        (asyncAlphaRead sched P g hBlock γ x₀ α₀ ω t)
        (asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω t)
        (asyncGradMapping sched P g hBlock γ x₀ α₀ ω t)
        (sched.idx t ω)) μ := by
  have := sched.isFiniteMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty Ω := ⟨fun ω ↦ Fin.elim0 (sched.idx 0 ω)⟩; simp [Measure.eq_zero_of_isEmpty μ]
  · let G : AsyncHistoryCode n p t × Fin n → ℝ := fun q ↦
      let pre := evalAsyncHistory hn P g hBlock γ x₀ α₀ t q.1
      let gm := sparseGradMapping P g hBlock γ q.2 pre.1
        (sparseGradEst P g q.2 pre.1 pre.2.1)
      F pre.1 pre.2.1 pre.2.2 gm q.2
    have heq : (fun ω ↦ F (asyncReadIterate sched P g hBlock γ x₀ α₀ ω t)
        (asyncAlphaRead sched P g hBlock γ x₀ α₀ ω t)
        (asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω t)
        (asyncGradMapping sched P g hBlock γ x₀ α₀ ω t)
        (sched.idx t ω)) =
        fun ω ↦ G (asyncHistoryCode sched t ω, sched.idx t ω) := by
      ext ω; simp [G, asyncGradMapping_apply, asyncGradEst_apply, evalAsyncHistory_asyncHistoryCode]
    rw [heq]
    exact integrable_of_finite_factor
      (((asyncHistoryCode_measurable sched t).mono (sched.ℱ.le t) le_rfl).prodMk
        (sched.idx_measurable t)) G

/-- One-step expectation helper for `(x̂_t, α̂^t, x_t)` paired with `sched.idx t ω`. -/
theorem integral_comp_asyncPre_idx_eq
    (Φ : EuclideanSpace ℝ (Fin p) → (Fin n → EuclideanSpace ℝ (Fin p)) →
      EuclideanSpace ℝ (Fin p) → Fin n → ℝ) (t : ℕ) :
    ∫ ω, Φ (asyncReadIterate sched P g hBlock γ x₀ α₀ ω t)
        (asyncAlphaRead sched P g hBlock γ x₀ α₀ ω t)
        (asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω t)
        (sched.idx t ω) ∂μ =
      ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n,
        Φ (asyncReadIterate sched P g hBlock γ x₀ α₀ ω t)
          (asyncAlphaRead sched P g hBlock γ x₀ α₀ ω t)
          (asyncVirtualIterate sched P g hBlock γ x₀ α₀ ω t) i ∂μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty Ω := ⟨fun ω ↦ Fin.elim0 (sched.idx 0 ω)⟩; simp [Measure.eq_zero_of_isEmpty μ]
  · let Ψ : AsyncHistoryCode n p t → Fin n → ℝ := fun c i ↦
      let pre := evalAsyncHistory hn P g hBlock γ x₀ α₀ t c
      Φ pre.1 pre.2.1 pre.2.2 i
    simpa [Ψ, evalAsyncHistory_asyncHistoryCode] using
      (integral_comp_idx_of_finite sched t (asyncHistoryCode_measurable sched t) Ψ).2

end IterateMeasurability

end MeasurabilityAndExpectation

end Papers.arxiv_1707_06468
