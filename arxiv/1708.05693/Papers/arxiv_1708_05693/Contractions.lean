module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. K. Patel, P. R. Patle, L. Budhia,
   D. Gopal, "Coincidence point results involving a generalized class of simulation functions",
   arXiv:1708.05693 (v1), https://arxiv.org/abs/1708.05693. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Topology.FixedPoint.SimulationFunction

/-!
# Contraction Families and Modified Property $C_G$ (`arXiv:1708.05693v1`)

Contraction definitions and displacement functionals from Sections 2–4 of D. K. Patel, P. R. Patle,
L. Budhia, and D. Gopal, *Coincidence point results involving a generalized class of simulation
functions* (`arXiv:1708.05693v1`, `main.tex`):

- `ciricCoincidenceMax` (`M(x, y)`),
- $(Z_G, g)$-contractions and generalized $(Z_G, g)$-contractions (`IsZGContraction`,
  `IsGeneralizedZGContraction`),
- Suzuki type $(Z_G, g)$-contractions and Suzuki type generalized $(Z_G, g)$-contractions
  (`IsSuzukiZGContraction`, `IsSuzukiGeneralizedZGContraction`), together with the ordinary
  simulation specialization `IsSuzukiZContractionWith`,
- modified property $C_G^m$ (`HasModCGProperty`) and the Ćirić-type rational quasi-contraction
  functional `quasiM` (`m(x, y)`), with positive and negative witnesses.

## Main declarations

- `ciricCoincidenceMax`, `ciricCoincidenceMax_picard_step_le`: four-term Ćirić coincidence
  displacement functional $M(x, y)$.
- `IsZGContractionWith`, `IsZGContraction`, `IsGeneralizedZGContractionWith`,
  `IsGeneralizedZGContraction`: $(Z_G, g)$-contraction and generalized $(Z_G, g)$-contraction
  predicates.
- `IsSuzukiZGContractionWith`, `IsSuzukiZGContraction`, `IsSuzukiZContractionWith`,
  `IsSuzukiGeneralizedZGContractionWith`, `IsSuzukiGeneralizedZGContraction`: Suzuki-type
  $(Z_G, g)$-contractions and hierarchy bridges.
- `HasModCGProperty`, `hasModCGProperty_div_one_add_sub`, `not_hasModCGProperty_sub_zero`:
  modified property $C_G^m$ and witnesses showing $G(s, t) = s / (s + 1) - t$ satisfies $C_G^m$
  at $c_G = 0$ whereas $G(s, t) = s - t$ fails $C_G^m$ at $c_G = 0$.
- `quasiM`, `ciricCoincidenceMax_le_quasiM`: five-term rational quasi-contraction functional
  $m(x, y)$.

## Source correspondence

- Definition 2.5 (`main.tex`, lines 117–125): `IsZGContractionWith`, `IsZGContraction`
- Definition 2.6 (`main.tex`, lines 127–135): `IsGeneralizedZGContractionWith`,
  `IsGeneralizedZGContraction`, `ciricCoincidenceMax`
- Definition 3.1 / Eq. (3.1) (`main.tex`, lines 164–172): `IsSuzukiZGContractionWith`,
  `IsSuzukiZGContraction`, `IsSuzukiZContractionWith`,
  `IsZGContractionWith.isSuzukiZGContractionWith`, `IsZGContraction.isSuzukiZGContraction`
- Definition 3.2 / Eq. (3.2) (`main.tex`, lines 174–183):
  `IsSuzukiGeneralizedZGContractionWith`, `IsSuzukiGeneralizedZGContraction`,
  `IsGeneralizedZGContractionWith.isSuzukiGeneralizedZGContractionWith`,
  `IsGeneralizedZGContraction.isSuzukiGeneralizedZGContraction`
- Definition 4.1 (`main.tex`, lines 415–422): `HasModCGProperty`,
  `hasModCGProperty_div_one_add_sub`, `not_hasModCGProperty_sub_zero`
- Section 4 displacement (`main.tex`, line 424): `quasiM`, `ciricCoincidenceMax_le_quasiM`

## Formalization notes

None for the definitions in this module; see `README.md` (`## Formalization Notes`) for Theorem 4.1
and Examples 3.1 and 4.1.
-/

@[expose] public section

namespace Papers.arxiv_1708_05693

section CiricCoincidenceMax

variable {X : Type*} [PseudoMetricSpace X]

/-- Four-term Ćirić coincidence displacement functional
$M(x, y) = \max\{d(gx, gy), d(gx, fx), d(gy, fy), \frac{d(gx, fy) + d(gy, fx)}{2}\}$. -/
noncomputable def ciricCoincidenceMax (f g : X → X) (x y : X) : ℝ :=
  max (max (dist (g x) (g y)) (dist (g x) (f x)))
    (max (dist (g y) (f y)) ((dist (g x) (f y) + dist (g y) (f x)) / 2))

/-- Explicit unfolding identity for `ciricCoincidenceMax`. -/
lemma ciricCoincidenceMax_def (f g : X → X) (x y : X) :
    ciricCoincidenceMax f g x y =
      max (max (dist (g x) (g y)) (dist (g x) (f x)))
        (max (dist (g y) (f y)) ((dist (g x) (f y) + dist (g y) (f x)) / 2)) :=
  rfl

/-- Evaluation formula for `ciricCoincidenceMax`. -/
lemma ciricCoincidenceMax_apply (f g : X → X) (x y : X) :
    ciricCoincidenceMax f g x y =
      max (max (dist (g x) (g y)) (dist (g x) (f x)))
        (max (dist (g y) (f y)) ((dist (g x) (f y) + dist (g y) (f x)) / 2)) :=
  rfl

/-- Nonnegativity of `ciricCoincidenceMax f g x y`. -/
lemma ciricCoincidenceMax_nonneg (f g : X → X) (x y : X) : 0 ≤ ciricCoincidenceMax f g x y :=
  le_trans dist_nonneg (le_trans (le_max_left _ _) (le_max_left _ _))

/-- Lower bound $d(gx, gy) \le M(x, y)$. -/
lemma dist_le_ciricCoincidenceMax (f g : X → X) (x y : X) :
    dist (g x) (g y) ≤ ciricCoincidenceMax f g x y :=
  le_trans (le_max_left _ _) (le_max_left _ _)

/-- Lower bound $d(gx, fx) \le M(x, y)$. -/
lemma dist_left_le_ciricCoincidenceMax (f g : X → X) (x y : X) :
    dist (g x) (f x) ≤ ciricCoincidenceMax f g x y :=
  le_trans (le_max_right _ _) (le_max_left _ _)

/-- Lower bound $d(gy, fy) \le M(x, y)$. -/
lemma dist_right_le_ciricCoincidenceMax (f g : X → X) (x y : X) :
    dist (g y) (f y) ≤ ciricCoincidenceMax f g x y :=
  le_trans (le_max_left _ _) (le_max_right _ _)

/-- Lower bound $\frac{d(gx, fy) + d(gy, fx)}{2} \le M(x, y)$. -/
lemma dist_avg_le_ciricCoincidenceMax (f g : X → X) (x y : X) :
    (dist (g x) (f y) + dist (g y) (f x)) / 2 ≤ ciricCoincidenceMax f g x y :=
  le_trans (le_max_right _ _) (le_max_right _ _)

/-- Characterization of upper bounds on `ciricCoincidenceMax f g x y`. -/
lemma ciricCoincidenceMax_le_iff {f g : X → X} {x y : X} {r : ℝ} :
    ciricCoincidenceMax f g x y ≤ r ↔
      dist (g x) (g y) ≤ r ∧ dist (g x) (f x) ≤ r ∧ dist (g y) (f y) ≤ r ∧
        (dist (g x) (f y) + dist (g y) (f x)) / 2 ≤ r := by
  simp only [ciricCoincidenceMax, max_le_iff, and_assoc]

/-- Symmetry of `ciricCoincidenceMax f g x y` in $x$ and $y$. -/
lemma ciricCoincidenceMax_comm (f g : X → X) (x y : X) :
    ciricCoincidenceMax f g x y = ciricCoincidenceMax f g y x := by
  refine le_antisymm (ciricCoincidenceMax_le_iff.mpr ?_) (ciricCoincidenceMax_le_iff.mpr ?_)
  · exact ⟨by rw [dist_comm]; exact dist_le_ciricCoincidenceMax f g y x,
      dist_right_le_ciricCoincidenceMax f g y x, dist_left_le_ciricCoincidenceMax f g y x,
      by rw [add_comm]; exact dist_avg_le_ciricCoincidenceMax f g y x⟩
  · exact ⟨by rw [dist_comm]; exact dist_le_ciricCoincidenceMax f g x y,
      dist_right_le_ciricCoincidenceMax f g x y, dist_left_le_ciricCoincidenceMax f g x y,
      by rw [add_comm]; exact dist_avg_le_ciricCoincidenceMax f g x y⟩

/-- At two coincidence points $v_1, v_2$, $M(v_1, v_2) = d(gv_1, gv_2)$. -/
lemma ciricCoincidenceMax_eq_dist_of_isCoincidencePt {f g : X → X} {v₁ v₂ : X}
    (hv₁ : Function.IsCoincidencePt f g v₁) (hv₂ : Function.IsCoincidencePt f g v₂) :
    ciricCoincidenceMax f g v₁ v₂ = dist (g v₁) (g v₂) := by
  refine le_antisymm (ciricCoincidenceMax_le_iff.mpr ?_) (dist_le_ciricCoincidenceMax f g v₁ v₂)
  rw [hv₁.eq, hv₂.eq]
  refine ⟨le_rfl, by simp, by simp, ?_⟩
  rw [dist_comm (g v₂) (g v₁)]
  linarith

/-- Along two consecutive Picard–Jungck steps $f(x) = g(x')$ and $f(x') = g(x'')$,
$M(x, x') \le \max\{d(gx, gx'), d(gx', gx'')\}$. -/
theorem ciricCoincidenceMax_picard_step_le {f g : X → X} {x x' x'' : X}
    (hx : f x = g x') (hx' : f x' = g x'') :
    ciricCoincidenceMax f g x x' ≤ max (dist (g x) (g x')) (dist (g x') (g x'')) := by
  refine ciricCoincidenceMax_le_iff.mpr ⟨le_max_left _ _, by rw [hx]; exact le_max_left _ _,
    by rw [hx']; exact le_max_right _ _, ?_⟩
  rw [hx, hx', dist_self, add_zero]
  linarith [dist_triangle (g x) (g x') (g x''),
    le_max_left (dist (g x) (g x')) (dist (g x') (g x'')),
    le_max_right (dist (g x) (g x')) (dist (g x') (g x''))]

end CiricCoincidenceMax

section ContractionDefinitions

variable {X : Type*} [PseudoMetricSpace X]

/-- A mapping $f : X \to X$ is a *$(Z_G, g)$-contraction* with respect to $\zeta$ (for $(G, c_G)$)
if $\zeta$ is a $C_G$-simulation function and $\zeta(d(fx, fy), d(gx, gy)) \ge c_G$ for all
$x, y \in X$ with $gx \neq gy$. -/
def IsZGContractionWith (G : ℝ → ℝ → ℝ) (cG : ℝ) (ζ : ℝ → ℝ → ℝ) (f g : X → X) : Prop :=
  IsCGSimulationFunction G cG ζ ∧
    ∀ x y : X, g x ≠ g y → cG ≤ ζ (dist (f x) (f y)) (dist (g x) (g y))

/-- Unfolding identity for `IsZGContractionWith`. -/
lemma isZGContractionWith_def (G : ℝ → ℝ → ℝ) (cG : ℝ) (ζ : ℝ → ℝ → ℝ) (f g : X → X) :
    IsZGContractionWith G cG ζ f g =
      (IsCGSimulationFunction G cG ζ ∧
        ∀ x y : X, g x ≠ g y → cG ≤ ζ (dist (f x) (f y)) (dist (g x) (g y))) :=
  rfl

/-- Unfolding characterization of `IsZGContractionWith`. -/
@[grind =]
lemma isZGContractionWith_iff {G : ℝ → ℝ → ℝ} {cG : ℝ} {ζ : ℝ → ℝ → ℝ} {f g : X → X} :
    IsZGContractionWith G cG ζ f g ↔
      IsCGSimulationFunction G cG ζ ∧
        ∀ x y : X, g x ≠ g y → cG ≤ ζ (dist (f x) (f y)) (dist (g x) (g y)) :=
  Iff.rfl

/-- A mapping $f : X \to X$ is a *$(Z_G, g)$-contraction* for $(G, c_G)$ if there exists a
$C_G$-simulation function $\zeta$ witnessing `IsZGContractionWith G cG ζ f g`. -/
def IsZGContraction (G : ℝ → ℝ → ℝ) (cG : ℝ) (f g : X → X) : Prop :=
  ∃ ζ : ℝ → ℝ → ℝ, IsZGContractionWith G cG ζ f g

/-- Unfolding identity for `IsZGContraction`. -/
lemma isZGContraction_def (G : ℝ → ℝ → ℝ) (cG : ℝ) (f g : X → X) :
    IsZGContraction G cG f g = ∃ ζ : ℝ → ℝ → ℝ, IsZGContractionWith G cG ζ f g :=
  rfl

/-- Unfolding characterization of `IsZGContraction`. -/
@[grind =]
lemma isZGContraction_iff {G : ℝ → ℝ → ℝ} {cG : ℝ} {f g : X → X} :
    IsZGContraction G cG f g ↔ ∃ ζ : ℝ → ℝ → ℝ, IsZGContractionWith G cG ζ f g :=
  Iff.rfl

/-- Specialization of $(Z_G, g)$-contractions to $g = \mathrm{id}$, $G(s, t) = s - t$, and
$c_G = 0$: ordinary $\mathcal{Z}$-contractions in the sense of Khojasteh–Shukla–Radenović. -/
theorem isZContractionWith_iff {ζ : ℝ → ℝ → ℝ} {f : X → X} :
    IsZGContractionWith (fun s t ↦ s - t) 0 ζ f id ↔
      IsSimulationFunction ζ ∧ ∀ x y : X, x ≠ y → 0 ≤ ζ (dist (f x) (f y)) (dist x y) := by
  simp [isZGContractionWith_iff, isCGSimulationFunction_sub_zero_iff]

/-- A mapping $f : X \to X$ is a *generalized $(Z_G, g)$-contraction* with respect to $\zeta$ (for
$(G, c_G)$) if $\zeta$ is a $C_G$-simulation function and $\zeta(d(fx, fy), M(x, y)) \ge c_G$ for
all $x, y \in X$ with $gx \neq gy$. -/
def IsGeneralizedZGContractionWith (G : ℝ → ℝ → ℝ) (cG : ℝ) (ζ : ℝ → ℝ → ℝ) (f g : X → X) :
    Prop :=
  IsCGSimulationFunction G cG ζ ∧
    ∀ x y : X, g x ≠ g y → cG ≤ ζ (dist (f x) (f y)) (ciricCoincidenceMax f g x y)

/-- Unfolding identity for `IsGeneralizedZGContractionWith`. -/
lemma isGeneralizedZGContractionWith_def (G : ℝ → ℝ → ℝ) (cG : ℝ) (ζ : ℝ → ℝ → ℝ)
    (f g : X → X) :
    IsGeneralizedZGContractionWith G cG ζ f g =
      (IsCGSimulationFunction G cG ζ ∧
        ∀ x y : X, g x ≠ g y → cG ≤ ζ (dist (f x) (f y)) (ciricCoincidenceMax f g x y)) :=
  rfl

/-- Unfolding characterization of `IsGeneralizedZGContractionWith`. -/
@[grind =]
lemma isGeneralizedZGContractionWith_iff {G : ℝ → ℝ → ℝ} {cG : ℝ} {ζ : ℝ → ℝ → ℝ}
    {f g : X → X} :
    IsGeneralizedZGContractionWith G cG ζ f g ↔
      IsCGSimulationFunction G cG ζ ∧
        ∀ x y : X, g x ≠ g y → cG ≤ ζ (dist (f x) (f y)) (ciricCoincidenceMax f g x y) :=
  Iff.rfl

/-- A mapping $f : X \to X$ is a *generalized $(Z_G, g)$-contraction* for $(G, c_G)$ if there
exists $\zeta$ witnessing `IsGeneralizedZGContractionWith G cG ζ f g`. -/
def IsGeneralizedZGContraction (G : ℝ → ℝ → ℝ) (cG : ℝ) (f g : X → X) : Prop :=
  ∃ ζ : ℝ → ℝ → ℝ, IsGeneralizedZGContractionWith G cG ζ f g

/-- Unfolding identity for `IsGeneralizedZGContraction`. -/
lemma isGeneralizedZGContraction_def (G : ℝ → ℝ → ℝ) (cG : ℝ) (f g : X → X) :
    IsGeneralizedZGContraction G cG f g =
      ∃ ζ : ℝ → ℝ → ℝ, IsGeneralizedZGContractionWith G cG ζ f g :=
  rfl

/-- Unfolding characterization of `IsGeneralizedZGContraction`. -/
@[grind =]
lemma isGeneralizedZGContraction_iff {G : ℝ → ℝ → ℝ} {cG : ℝ} {f g : X → X} :
    IsGeneralizedZGContraction G cG f g ↔
      ∃ ζ : ℝ → ℝ → ℝ, IsGeneralizedZGContractionWith G cG ζ f g :=
  Iff.rfl

/-- A mapping $f : X \to X$ is a *Suzuki type $(Z_G, g)$-contraction* with respect to $\zeta$ (for
$(G, c_G)$) if $\zeta$ is a $C_G$-simulation function and for all $x, y \in X$ with $gx \neq gy$,
$\frac{1}{2} d(gx, fx) < d(gx, gy) \implies c_G \le \zeta(d(fx, fy), d(gx, gy))$. -/
def IsSuzukiZGContractionWith (G : ℝ → ℝ → ℝ) (cG : ℝ) (ζ : ℝ → ℝ → ℝ) (f g : X → X) : Prop :=
  IsCGSimulationFunction G cG ζ ∧
    ∀ x y : X, g x ≠ g y → (1 / 2 : ℝ) * dist (g x) (f x) < dist (g x) (g y) →
      cG ≤ ζ (dist (f x) (f y)) (dist (g x) (g y))

/-- Unfolding identity for `IsSuzukiZGContractionWith`. -/
lemma isSuzukiZGContractionWith_def (G : ℝ → ℝ → ℝ) (cG : ℝ) (ζ : ℝ → ℝ → ℝ) (f g : X → X) :
    IsSuzukiZGContractionWith G cG ζ f g =
      (IsCGSimulationFunction G cG ζ ∧
        ∀ x y : X, g x ≠ g y → (1 / 2 : ℝ) * dist (g x) (f x) < dist (g x) (g y) →
          cG ≤ ζ (dist (f x) (f y)) (dist (g x) (g y))) :=
  rfl

/-- Unfolding characterization of `IsSuzukiZGContractionWith`. -/
@[grind =]
lemma isSuzukiZGContractionWith_iff {G : ℝ → ℝ → ℝ} {cG : ℝ} {ζ : ℝ → ℝ → ℝ} {f g : X → X} :
    IsSuzukiZGContractionWith G cG ζ f g ↔
      IsCGSimulationFunction G cG ζ ∧
        ∀ x y : X, g x ≠ g y → (1 / 2 : ℝ) * dist (g x) (f x) < dist (g x) (g y) →
          cG ≤ ζ (dist (f x) (f y)) (dist (g x) (g y)) :=
  Iff.rfl

/-- A mapping $f : X \to X$ is a *Suzuki type $(Z_G, g)$-contraction* for $(G, c_G)$ if there
exists $\zeta$ witnessing `IsSuzukiZGContractionWith G cG ζ f g`. -/
def IsSuzukiZGContraction (G : ℝ → ℝ → ℝ) (cG : ℝ) (f g : X → X) : Prop :=
  ∃ ζ : ℝ → ℝ → ℝ, IsSuzukiZGContractionWith G cG ζ f g

/-- Unfolding identity for `IsSuzukiZGContraction`. -/
lemma isSuzukiZGContraction_def (G : ℝ → ℝ → ℝ) (cG : ℝ) (f g : X → X) :
    IsSuzukiZGContraction G cG f g = ∃ ζ : ℝ → ℝ → ℝ, IsSuzukiZGContractionWith G cG ζ f g :=
  rfl

/-- Unfolding characterization of `IsSuzukiZGContraction`. -/
@[grind =]
lemma isSuzukiZGContraction_iff {G : ℝ → ℝ → ℝ} {cG : ℝ} {f g : X → X} :
    IsSuzukiZGContraction G cG f g ↔ ∃ ζ : ℝ → ℝ → ℝ, IsSuzukiZGContractionWith G cG ζ f g :=
  Iff.rfl

/-- Every $(Z_G, g)$-contraction with respect to $\zeta$ is a Suzuki type $(Z_G, g)$-contraction
with respect to $\zeta$. -/
theorem IsZGContractionWith.isSuzukiZGContractionWith {G : ℝ → ℝ → ℝ} {cG : ℝ}
    {ζ : ℝ → ℝ → ℝ} {f g : X → X} (h : IsZGContractionWith G cG ζ f g) :
    IsSuzukiZGContractionWith G cG ζ f g :=
  ⟨h.1, fun x y hne _ ↦ h.2 x y hne⟩

/-- Every $(Z_G, g)$-contraction is a Suzuki type $(Z_G, g)$-contraction. -/
theorem IsZGContraction.isSuzukiZGContraction {G : ℝ → ℝ → ℝ} {cG : ℝ} {f g : X → X}
    (h : IsZGContraction G cG f g) : IsSuzukiZGContraction G cG f g :=
  let ⟨ζ, hζ⟩ := h
  ⟨ζ, hζ.isSuzukiZGContractionWith⟩

/-- A mapping $f : X \to X$ is a *Suzuki type $\mathcal{Z}$-contraction with respect to $\zeta$*
(specialization of `IsSuzukiZGContractionWith` to $g = \mathrm{id}$, $G(s, t) = s - t$, and
$c_G = 0$). -/
def IsSuzukiZContractionWith (ζ : ℝ → ℝ → ℝ) (f : X → X) : Prop :=
  IsSuzukiZGContractionWith (fun s t ↦ s - t) 0 ζ f id

/-- Explicit unfolding identity for `IsSuzukiZContractionWith`. -/
lemma isSuzukiZContractionWith_def (ζ : ℝ → ℝ → ℝ) (f : X → X) :
    IsSuzukiZContractionWith ζ f = IsSuzukiZGContractionWith (fun s t ↦ s - t) 0 ζ f id :=
  rfl

/-- Equivalent characterization of `IsSuzukiZContractionWith ζ f` in terms of
`IsSimulationFunction ζ`. -/
@[grind =]
theorem isSuzukiZContractionWith_iff {ζ : ℝ → ℝ → ℝ} {f : X → X} :
    IsSuzukiZContractionWith ζ f ↔
      IsSimulationFunction ζ ∧
        ∀ x y : X, x ≠ y → (1 / 2 : ℝ) * dist x (f x) < dist x y →
          0 ≤ ζ (dist (f x) (f y)) (dist x y) := by
  simp [IsSuzukiZContractionWith, isSuzukiZGContractionWith_iff,
    isCGSimulationFunction_sub_zero_iff]

/-- A mapping $f : X \to X$ is a *Suzuki type generalized $(Z_G, g)$-contraction* with respect to
$\zeta$ (for $(G, c_G)$) if $\zeta$ is a $C_G$-simulation function and for all $x, y \in X$ with
$gx \neq gy$, $\frac{1}{2} d(gx, fx) < d(gx, gy) \implies c_G \le \zeta(d(fx, fy), M(x, y))$. -/
def IsSuzukiGeneralizedZGContractionWith (G : ℝ → ℝ → ℝ) (cG : ℝ) (ζ : ℝ → ℝ → ℝ)
    (f g : X → X) : Prop :=
  IsCGSimulationFunction G cG ζ ∧
    ∀ x y : X, g x ≠ g y → (1 / 2 : ℝ) * dist (g x) (f x) < dist (g x) (g y) →
      cG ≤ ζ (dist (f x) (f y)) (ciricCoincidenceMax f g x y)

/-- Unfolding identity for `IsSuzukiGeneralizedZGContractionWith`. -/
lemma isSuzukiGeneralizedZGContractionWith_def (G : ℝ → ℝ → ℝ) (cG : ℝ) (ζ : ℝ → ℝ → ℝ)
    (f g : X → X) :
    IsSuzukiGeneralizedZGContractionWith G cG ζ f g =
      (IsCGSimulationFunction G cG ζ ∧
        ∀ x y : X, g x ≠ g y → (1 / 2 : ℝ) * dist (g x) (f x) < dist (g x) (g y) →
          cG ≤ ζ (dist (f x) (f y)) (ciricCoincidenceMax f g x y)) :=
  rfl

/-- Unfolding characterization of `IsSuzukiGeneralizedZGContractionWith`. -/
@[grind =]
lemma isSuzukiGeneralizedZGContractionWith_iff {G : ℝ → ℝ → ℝ} {cG : ℝ} {ζ : ℝ → ℝ → ℝ}
    {f g : X → X} :
    IsSuzukiGeneralizedZGContractionWith G cG ζ f g ↔
      IsCGSimulationFunction G cG ζ ∧
        ∀ x y : X, g x ≠ g y → (1 / 2 : ℝ) * dist (g x) (f x) < dist (g x) (g y) →
          cG ≤ ζ (dist (f x) (f y)) (ciricCoincidenceMax f g x y) :=
  Iff.rfl

/-- A mapping $f : X \to X$ is a *Suzuki type generalized $(Z_G, g)$-contraction* for $(G, c_G)$ if
there exists $\zeta$ witnessing `IsSuzukiGeneralizedZGContractionWith G cG ζ f g`. -/
def IsSuzukiGeneralizedZGContraction (G : ℝ → ℝ → ℝ) (cG : ℝ) (f g : X → X) : Prop :=
  ∃ ζ : ℝ → ℝ → ℝ, IsSuzukiGeneralizedZGContractionWith G cG ζ f g

/-- Unfolding identity for `IsSuzukiGeneralizedZGContraction`. -/
lemma isSuzukiGeneralizedZGContraction_def (G : ℝ → ℝ → ℝ) (cG : ℝ) (f g : X → X) :
    IsSuzukiGeneralizedZGContraction G cG f g =
      ∃ ζ : ℝ → ℝ → ℝ, IsSuzukiGeneralizedZGContractionWith G cG ζ f g :=
  rfl

/-- Unfolding characterization of `IsSuzukiGeneralizedZGContraction`. -/
@[grind =]
lemma isSuzukiGeneralizedZGContraction_iff {G : ℝ → ℝ → ℝ} {cG : ℝ} {f g : X → X} :
    IsSuzukiGeneralizedZGContraction G cG f g ↔
      ∃ ζ : ℝ → ℝ → ℝ, IsSuzukiGeneralizedZGContractionWith G cG ζ f g :=
  Iff.rfl

/-- Every generalized $(Z_G, g)$-contraction with respect to $\zeta$ is a Suzuki type generalized
$(Z_G, g)$-contraction with respect to $\zeta$. -/
theorem IsGeneralizedZGContractionWith.isSuzukiGeneralizedZGContractionWith {G : ℝ → ℝ → ℝ}
    {cG : ℝ} {ζ : ℝ → ℝ → ℝ} {f g : X → X} (h : IsGeneralizedZGContractionWith G cG ζ f g) :
    IsSuzukiGeneralizedZGContractionWith G cG ζ f g :=
  ⟨h.1, fun x y hne _ ↦ h.2 x y hne⟩

/-- Every generalized $(Z_G, g)$-contraction is a Suzuki type generalized $(Z_G, g)$-contraction.
-/
theorem IsGeneralizedZGContraction.isSuzukiGeneralizedZGContraction {G : ℝ → ℝ → ℝ} {cG : ℝ}
    {f g : X → X} (h : IsGeneralizedZGContraction G cG f g) :
    IsSuzukiGeneralizedZGContraction G cG f g :=
  let ⟨ζ, hζ⟩ := h
  ⟨ζ, hζ.isSuzukiGeneralizedZGContractionWith⟩

end ContractionDefinitions

section RationalQuasiDefinitions

/-- Modified property $C_G^m$ (Definition 4.1): a mapping $G : \mathbb{R} \to \mathbb{R} \to
\mathbb{R}$ satisfies property $C_G^m$ at threshold $c_G \ge 0$ if for all $s, t \ge 0$,
$G(s, t) > c_G \implies \frac{s}{s + 1} > t$, and $G(t, t) \le c_G$ for all $t \ge 0$. -/
def HasModCGProperty (G : ℝ → ℝ → ℝ) (cG : ℝ) : Prop :=
  0 ≤ cG ∧ (∀ s ≥ 0, ∀ t ≥ 0, cG < G s t → t < s / (s + 1)) ∧ ∀ t ≥ 0, G t t ≤ cG

/-- Explicit unfolding identity for `HasModCGProperty`. -/
lemma hasModCGProperty_def (G : ℝ → ℝ → ℝ) (cG : ℝ) :
    HasModCGProperty G cG =
      (0 ≤ cG ∧ (∀ s ≥ 0, ∀ t ≥ 0, cG < G s t → t < s / (s + 1)) ∧ ∀ t ≥ 0, G t t ≤ cG) :=
  rfl

/-- Unfolding characterization of `HasModCGProperty`. -/
@[grind =]
lemma hasModCGProperty_iff {G : ℝ → ℝ → ℝ} {cG : ℝ} :
    HasModCGProperty G cG ↔
      0 ≤ cG ∧ (∀ s ≥ 0, ∀ t ≥ 0, cG < G s t → t < s / (s + 1)) ∧ ∀ t ≥ 0, G t t ≤ cG :=
  Iff.rfl

/-- Nonnegativity of $c_G$ for `HasModCGProperty`. -/
lemma HasModCGProperty.nonneg {G : ℝ → ℝ → ℝ} {cG : ℝ} (h : HasModCGProperty G cG) : 0 ≤ cG :=
  h.1

/-- Rational upper-bound implication $t < s / (s + 1)$ from $c_G < G(s, t)$. -/
lemma HasModCGProperty.lt_div_of_gt {G : ℝ → ℝ → ℝ} {cG : ℝ} (h : HasModCGProperty G cG)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hgt : cG < G s t) : t < s / (s + 1) :=
  h.2.1 s hs t ht hgt

/-- Diagonal bound $G(t, t) \le c_G$ for `HasModCGProperty`. -/
lemma HasModCGProperty.self_le {G : ℝ → ℝ → ℝ} {cG : ℝ} (h : HasModCGProperty G cG)
    {t : ℝ} (ht : 0 ≤ t) : G t t ≤ cG :=
  h.2.2 t ht

/-- Positive witness for `HasModCGProperty`: the $C$-class function
$G(s, t) = \frac{s}{s + 1} - t$ satisfies property $C_G^m$ at threshold $c_G = 0$. -/
theorem hasModCGProperty_div_one_add_sub :
    HasModCGProperty (fun s t : ℝ ↦ s / (s + 1) - t) 0 := by
  refine ⟨le_rfl, fun _ _ _ _ hgt ↦ by linarith, fun t ht ↦ ?_⟩
  have hpos : 0 < t + 1 := by linarith
  have hle : t / (t + 1) ≤ t := (div_le_iff₀ hpos).mpr (by nlinarith)
  linarith

/-- Negative witness for `HasModCGProperty`: subtraction $G(s, t) = s - t$ at $c_G = 0$ does not
satisfy property $C_G^m$ (failing at $(s, t) = (2, 1)$ where $2 - 1 > 0$ yet $1 \not< 2/3$). -/
theorem not_hasModCGProperty_sub_zero :
    ¬ HasModCGProperty (fun s t : ℝ ↦ s - t) 0 := fun h ↦ by
  have hlt := h.lt_div_of_gt (s := 2) (t := 1) (by norm_num) zero_le_one (by norm_num)
  norm_num at hlt

variable {X : Type*} [PseudoMetricSpace X]

/-- Five-term rational quasi-contraction displacement functional
$m(x, y) = \max\{d(gx, gy), d(gx, fx), d(gy, fy), d(gx, fy), d(gy, fx)\}$. -/
noncomputable def quasiM (f g : X → X) (x y : X) : ℝ :=
  max (max (dist (g x) (g y)) (dist (g x) (f x)))
    (max (dist (g y) (f y)) (max (dist (g x) (f y)) (dist (g y) (f x))))

/-- Explicit unfolding identity for `quasiM`. -/
lemma quasiM_def (f g : X → X) (x y : X) :
    quasiM f g x y =
      max (max (dist (g x) (g y)) (dist (g x) (f x)))
        (max (dist (g y) (f y)) (max (dist (g x) (f y)) (dist (g y) (f x)))) :=
  rfl

/-- Evaluation formula for `quasiM`. -/
lemma quasiM_apply (f g : X → X) (x y : X) :
    quasiM f g x y =
      max (max (dist (g x) (g y)) (dist (g x) (f x)))
        (max (dist (g y) (f y)) (max (dist (g x) (f y)) (dist (g y) (f x)))) :=
  rfl

/-- Nonnegativity of `quasiM f g x y`. -/
lemma quasiM_nonneg (f g : X → X) (x y : X) : 0 ≤ quasiM f g x y :=
  le_trans dist_nonneg (le_trans (le_max_left _ _) (le_max_left _ _))

/-- Lower bound $d(gx, gy) \le m(x, y)$. -/
lemma dist_le_quasiM (f g : X → X) (x y : X) : dist (g x) (g y) ≤ quasiM f g x y :=
  le_trans (le_max_left _ _) (le_max_left _ _)

/-- Lower bound $d(gx, fx) \le m(x, y)$. -/
lemma dist_left_le_quasiM (f g : X → X) (x y : X) : dist (g x) (f x) ≤ quasiM f g x y :=
  le_trans (le_max_right _ _) (le_max_left _ _)

/-- Lower bound $d(gy, fy) \le m(x, y)$. -/
lemma dist_right_le_quasiM (f g : X → X) (x y : X) : dist (g y) (f y) ≤ quasiM f g x y :=
  le_trans (le_max_left _ _) (le_max_right _ _)

/-- Lower bound $d(gx, fy) \le m(x, y)$. -/
lemma dist_cross_left_le_quasiM (f g : X → X) (x y : X) : dist (g x) (f y) ≤ quasiM f g x y :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Lower bound $d(gy, fx) \le m(x, y)$. -/
lemma dist_cross_right_le_quasiM (f g : X → X) (x y : X) : dist (g y) (f x) ≤ quasiM f g x y :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Characterization of upper bounds on `quasiM f g x y`. -/
lemma quasiM_le_iff {f g : X → X} {x y : X} {r : ℝ} :
    quasiM f g x y ≤ r ↔
      dist (g x) (g y) ≤ r ∧ dist (g x) (f x) ≤ r ∧ dist (g y) (f y) ≤ r ∧
        dist (g x) (f y) ≤ r ∧ dist (g y) (f x) ≤ r := by
  simp only [quasiM, max_le_iff, and_assoc]

/-- Symmetry of `quasiM f g x y` in $x$ and $y$. -/
lemma quasiM_comm (f g : X → X) (x y : X) : quasiM f g x y = quasiM f g y x := by
  refine le_antisymm (quasiM_le_iff.mpr ?_) (quasiM_le_iff.mpr ?_)
  · exact ⟨by rw [dist_comm]; exact dist_le_quasiM f g y x,
      dist_right_le_quasiM f g y x, dist_left_le_quasiM f g y x,
      dist_cross_right_le_quasiM f g y x, dist_cross_left_le_quasiM f g y x⟩
  · exact ⟨by rw [dist_comm]; exact dist_le_quasiM f g x y,
      dist_right_le_quasiM f g x y, dist_left_le_quasiM f g x y,
      dist_cross_right_le_quasiM f g x y, dist_cross_left_le_quasiM f g x y⟩

/-- At two coincidence points $v_1, v_2$, $m(v_1, v_2) = d(gv_1, gv_2)$. -/
lemma quasiM_eq_dist_of_isCoincidencePt {f g : X → X} {v₁ v₂ : X}
    (hv₁ : Function.IsCoincidencePt f g v₁) (hv₂ : Function.IsCoincidencePt f g v₂) :
    quasiM f g v₁ v₂ = dist (g v₁) (g v₂) := by
  refine le_antisymm (quasiM_le_iff.mpr ?_) (dist_le_quasiM f g v₁ v₂)
  rw [hv₁.eq, hv₂.eq]
  exact ⟨le_rfl, by simp, by simp, le_rfl, by rw [dist_comm]⟩

/-- Comparison $M(x, y) \le m(x, y)$ between the four-term and five-term functionals. -/
theorem ciricCoincidenceMax_le_quasiM (f g : X → X) (x y : X) :
    ciricCoincidenceMax f g x y ≤ quasiM f g x y := by
  refine ciricCoincidenceMax_le_iff.mpr ⟨dist_le_quasiM f g x y, dist_left_le_quasiM f g x y,
    dist_right_le_quasiM f g x y, ?_⟩
  linarith [dist_cross_left_le_quasiM f g x y, dist_cross_right_le_quasiM f g x y]

end RationalQuasiDefinitions

end Papers.arxiv_1708_05693
