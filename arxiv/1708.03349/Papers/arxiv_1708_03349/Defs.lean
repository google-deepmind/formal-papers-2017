module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Attan, Donatien Gaparayi, A. Nourou
   Issa, "Another super-identity equivalent to the Hom-Malcev super-identity", arXiv:1708.03349v2
   (https://arxiv.org/abs/1708.03349). Copyright (c) 2017 Sylvain Attan, Donatien Gaparayi,
   A. Nourou Issa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.HomLieSuperalgebra

/-!
# Definitions for Hom-Malcev Superalgebras and the Four-Variable Function `G`

Formalization of the definitions, auxiliary four-variable multilinear function `G`, and super
identities from Section 1 and Section 2 of Sylvain Attan, Donatien Gaparayi, and A. Nourou Issa,
*Another super-identity equivalent to the Hom-Malcev super-identity* (`arXiv:1708.03349v2`).

## Main declarations

- `Papers.arxiv_1708_03349.auxG`: the four-variable function `G(w, x, y, z)` defined in Eq. (8).
- `Papers.arxiv_1708_03349.cyclicJacobiSumG`: the four-term cyclic sum `g(w, x, y, z)`
  introduced in Lemma 2.7 (Eq. (9)) and the proof of Lemma 2.8.
- `Papers.arxiv_1708_03349.SatisfiesHomMalcevIdentity`: the defining Hom-Malcev super-identity
  of Definition 2.3 (Eq. (4)).
- `Papers.arxiv_1708_03349.SatisfiesMainSuperIdentity`: the super-identity (Eq. (3)) of
  Theorem 1.1.
- `Papers.arxiv_1708_03349.homLie_is_homMalcev`: Remark 2.4 observing that every Hom-Lie
  superalgebra is a Hom-Malcev superalgebra.

## Source correspondence

- `main.tex` (`arXiv:1708.03349v2`):
  - Eq. (4) and Definition 2.3, lines 82–85 and 136–144: `SatisfiesHomMalcevIdentity`.
  - Eq. (5), lines 87–90: `Superalgebra.SatisfiesHomMalcevAltIdentity`.
  - Theorem 1.1, Eq. (3), lines 71–79: `SatisfiesMainSuperIdentity`.
  - Remark 2.4, lines 145–148: `homLie_is_homMalcev`.
  - Eq. (8), lines 193–196: `auxG`.
  - Eq. (9), lines 233–235 and 282–286: `cyclicJacobiSumG`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the comparison of Definition 2.3 (Eq. (4)) with
Eq. (5) and minor typographical notes in `main.tex`.
-/

@[expose] public section

namespace Papers.arxiv_1708_03349

open Superalgebra

universe u v

section CoreDefinitions
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [HomSuperalgebra R ℳ]

/-- The four-variable multilinear function `G(w, x, y, z)` introduced in Eq. (8):
`G(w, x, y, z) = J̃_M(w * x, α(y), α(z)) - (-1) ^ (i * l) • (α²(x) * J̃_M(w, y, z)) -
(-1) ^ (l * (i + j + k)) • (J̃_M(x, y, z) * α²(w))`
for homogeneous `w ∈ ℳ l`, `x ∈ ℳ i`, `y ∈ ℳ j`, `z ∈ ℳ k`. -/
def auxG (l i j k : ZMod 2) (w x y z : M) : M :=
  homSuperJacobian ℳ (l + i) j k
      (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) -
    koszulSign i l •
      HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x))
        (homSuperJacobian ℳ l j k w y z) -
    koszulSign l (i + j + k) •
      HomSuperalgebra.mul ℳ (homSuperJacobian ℳ i j k x y z)
        (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w))

/-- Definitional unfolding of `auxG`. -/
theorem auxG_def (l i j k : ZMod 2) (w x y z : M) :
    auxG ℳ l i j k w x y z =
      homSuperJacobian ℳ (l + i) j k
          (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) -
        koszulSign i l •
          HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x))
            (homSuperJacobian ℳ l j k w y z) -
        koszulSign l (i + j + k) •
          HomSuperalgebra.mul ℳ (homSuperJacobian ℳ i j k x y z)
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w)) := rfl

/-- Evaluation formula for `auxG`. -/
@[simp, grind =]
theorem auxG_apply (l i j k : ZMod 2) (w x y z : M) :
    auxG ℳ l i j k w x y z =
      homSuperJacobian ℳ (l + i) j k
          (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) -
        koszulSign i l •
          HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x))
            (homSuperJacobian ℳ l j k w y z) -
        koszulSign l (i + j + k) •
          HomSuperalgebra.mul ℳ (homSuperJacobian ℳ i j k x y z)
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w)) := rfl

/-- Equivalent decomposition (Eq. (13)) of `J̃_M(w * x, α(y), α(z))` in terms of `G`:
`J̃_M(w * x, α(y), α(z)) = (-1) ^ (i * l) • (α²(x) * J̃_M(w, y, z)) +
(-1) ^ (l * (i + j + k)) • (J̃_M(x, y, z) * α²(w)) + G(w, x, y, z)`. -/
theorem homSuperJacobian_mul_twist_eq_add_auxG (l i j k : ZMod 2) (w x y z : M) :
    homSuperJacobian ℳ (l + i) j k
        (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) =
      koszulSign i l •
          HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x))
            (homSuperJacobian ℳ l j k w y z) +
        koszulSign l (i + j + k) •
          HomSuperalgebra.mul ℳ (homSuperJacobian ℳ i j k x y z)
            (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w)) +
        auxG ℳ l i j k w x y z := by
  rw [auxG_apply]
  abel

/-- On homogeneous elements `w ∈ ℳ l`, `x ∈ ℳ i`, `y ∈ ℳ j`, `z ∈ ℳ k`, `auxG ℳ l i j k w x y z`
belongs to `ℳ (l + i + j + k)`. -/
theorem auxG_mem {l i j k : ZMod 2} {w x y z : M}
    (hw : w ∈ ℳ l) (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hz : z ∈ ℳ k) :
    auxG ℳ l i j k w x y z ∈ ℳ (l + i + j + k) := by
  rw [auxG_apply]
  have h1 : homSuperJacobian ℳ (l + i) j k
      (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) ∈
      ℳ (l + i + j + k) :=
    homSuperJacobian_mem ℳ (HomSuperalgebra.mul_mem_grading hw hx)
      (HomSuperalgebra.twist_mem_grading hy) (HomSuperalgebra.twist_mem_grading hz)
  have h2 : koszulSign i l •
      HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x))
        (homSuperJacobian ℳ l j k w y z) ∈ ℳ (l + i + j + k) := by
    have hm : HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x))
        (homSuperJacobian ℳ l j k w y z) ∈ ℳ (i + (l + j + k)) :=
      HomSuperalgebra.mul_mem_grading (HomSuperalgebra.twist_twist_mem ℳ hx)
        (homSuperJacobian_mem ℳ hw hy hz)
    rw [show i + (l + j + k) = l + i + j + k by ring] at hm
    rcases Int.units_eq_one_or (koszulSign i l) with h | h
    · simp only [h, one_smul]; exact hm
    · simp only [h, Units.neg_smul, one_smul]; exact neg_mem hm
  have h3 : koszulSign l (i + j + k) •
      HomSuperalgebra.mul ℳ (homSuperJacobian ℳ i j k x y z)
        (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w)) ∈ ℳ (l + i + j + k) := by
    have hm : HomSuperalgebra.mul ℳ (homSuperJacobian ℳ i j k x y z)
        (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w)) ∈ ℳ (i + j + k + l) :=
      HomSuperalgebra.mul_mem_grading (homSuperJacobian_mem ℳ hx hy hz)
        (HomSuperalgebra.twist_twist_mem ℳ hw)
    rw [show i + j + k + l = l + i + j + k by ring] at hm
    rcases Int.units_eq_one_or (koszulSign l (i + j + k)) with h | h
    · simp only [h, one_smul]; exact hm
    · simp only [h, Units.neg_smul, one_smul]; exact neg_mem hm
  exact sub_mem (sub_mem h1 h2) h3

/-- The four-term cyclic sum `g(w, x, y, z)` appearing in Lemma 2.7 (Eq. (9)) and the proof
of Lemma 2.8 (`main.tex` lines 282–286):
`g(w, x, y, z) = J̃_M(w * x, α(y), α(z)) + (-1) ^ (l * (i + j + k)) • J̃_M(x * y, α(z), α(w)) +
(-1) ^ ((j + k) * (i + l)) • J̃_M(y * z, α(w), α(x)) +
(-1) ^ (k * (i + j + l)) • J̃_M(z * w, α(x), α(y))`. -/
def cyclicJacobiSumG (l i j k : ZMod 2) (w x y z : M) : M :=
  homSuperJacobian ℳ (l + i) j k
      (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) +
    koszulSign l (i + j + k) •
      homSuperJacobian ℳ (i + j) k l
        (HomSuperalgebra.mul ℳ x y) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.twist ℳ w) +
    koszulSign (j + k) (i + l) •
      homSuperJacobian ℳ (j + k) l i
        (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x) +
    koszulSign k (i + j + l) •
      homSuperJacobian ℳ (k + l) i j
        (HomSuperalgebra.mul ℳ z w) (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.twist ℳ y)

/-- Definitional unfolding of `cyclicJacobiSumG`. -/
theorem cyclicJacobiSumG_def (l i j k : ZMod 2) (w x y z : M) :
    cyclicJacobiSumG ℳ l i j k w x y z =
      homSuperJacobian ℳ (l + i) j k
          (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) +
        koszulSign l (i + j + k) •
          homSuperJacobian ℳ (i + j) k l
            (HomSuperalgebra.mul ℳ x y) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.twist ℳ w) +
        koszulSign (j + k) (i + l) •
          homSuperJacobian ℳ (j + k) l i
            (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x) +
        koszulSign k (i + j + l) •
          homSuperJacobian ℳ (k + l) i j
            (HomSuperalgebra.mul ℳ z w) (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.twist ℳ y) :=
  rfl

/-- Evaluation formula for `cyclicJacobiSumG`. -/
@[simp, grind =]
theorem cyclicJacobiSumG_apply (l i j k : ZMod 2) (w x y z : M) :
    cyclicJacobiSumG ℳ l i j k w x y z =
      homSuperJacobian ℳ (l + i) j k
          (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) +
        koszulSign l (i + j + k) •
          homSuperJacobian ℳ (i + j) k l
            (HomSuperalgebra.mul ℳ x y) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.twist ℳ w) +
        koszulSign (j + k) (i + l) •
          homSuperJacobian ℳ (j + k) l i
            (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x) +
        koszulSign k (i + j + l) •
          homSuperJacobian ℳ (k + l) i j
            (HomSuperalgebra.mul ℳ z w) (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.twist ℳ y) :=
  rfl

/-- The defining Hom-Malcev super-identity (Eq. (4), Definition 2.3) on homogeneous elements:
`2 • α²(t) * J̃_M(x, y, z) = J̃_M(α(t), α(x), y * z) +
(-1) ^ (i * (j + k)) • J̃_M(α(t), α(y), z * x) +
(-1) ^ (k * (i + j)) • J̃_M(α(t), α(z), x * y)`. -/
def SatisfiesHomMalcevIdentity : Prop :=
  ∀ ⦃l i j k : ZMod 2⦄ ⦃t x y z : M⦄,
    t ∈ ℳ l → x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
      (2 : R) • HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ t))
          (homSuperJacobian ℳ i j k x y z) =
        homSuperJacobian ℳ l i (j + k)
            (HomSuperalgebra.twist ℳ t) (HomSuperalgebra.twist ℳ x) (HomSuperalgebra.mul ℳ y z) +
          koszulSign i (j + k) •
            homSuperJacobian ℳ l j (k + i)
              (HomSuperalgebra.twist ℳ t) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.mul ℳ z x) +
          koszulSign k (i + j) •
            homSuperJacobian ℳ l k (i + j)
              (HomSuperalgebra.twist ℳ t) (HomSuperalgebra.twist ℳ z) (HomSuperalgebra.mul ℳ x y)

/-- Definitional unfolding of `SatisfiesHomMalcevIdentity`. -/
theorem satisfiesHomMalcevIdentity_def :
    SatisfiesHomMalcevIdentity ℳ =
      ∀ ⦃l i j k : ZMod 2⦄ ⦃t x y z : M⦄,
        t ∈ ℳ l → x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          (2 : R) • HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ t))
              (homSuperJacobian ℳ i j k x y z) =
            homSuperJacobian ℳ l i (j + k)
                (HomSuperalgebra.twist ℳ t) (HomSuperalgebra.twist ℳ x)
                (HomSuperalgebra.mul ℳ y z) +
              koszulSign i (j + k) •
                homSuperJacobian ℳ l j (k + i)
                  (HomSuperalgebra.twist ℳ t) (HomSuperalgebra.twist ℳ y)
                  (HomSuperalgebra.mul ℳ z x) +
              koszulSign k (i + j) •
                homSuperJacobian ℳ l k (i + j)
                  (HomSuperalgebra.twist ℳ t) (HomSuperalgebra.twist ℳ z)
                  (HomSuperalgebra.mul ℳ x y) := rfl

/-- Characterization of `SatisfiesHomMalcevIdentity`. -/
@[simp, grind =]
theorem satisfiesHomMalcevIdentity_iff :
    SatisfiesHomMalcevIdentity ℳ ↔
      ∀ (l i j k : ZMod 2) (t x y z : M),
        t ∈ ℳ l → x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          (2 : R) • HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ t))
              (homSuperJacobian ℳ i j k x y z) =
            homSuperJacobian ℳ l i (j + k)
                (HomSuperalgebra.twist ℳ t) (HomSuperalgebra.twist ℳ x)
                (HomSuperalgebra.mul ℳ y z) +
              koszulSign i (j + k) •
                homSuperJacobian ℳ l j (k + i)
                  (HomSuperalgebra.twist ℳ t) (HomSuperalgebra.twist ℳ y)
                  (HomSuperalgebra.mul ℳ z x) +
              koszulSign k (i + j) •
                homSuperJacobian ℳ l k (i + j)
                  (HomSuperalgebra.twist ℳ t) (HomSuperalgebra.twist ℳ z)
                  (HomSuperalgebra.mul ℳ x y) :=
  ⟨fun h _ _ _ _ _ _ _ _ ht hx hy hz ↦ h ht hx hy hz,
   fun h _ _ _ _ _ _ _ _ ht hx hy hz ↦ h _ _ _ _ _ _ _ _ ht hx hy hz⟩

/-- The main super-identity (Eq. (3)) of Theorem 1.1:
`J̃_M(w * x, α(y), α(z)) = α²(w) * J̃_M(x, y, z) +
(-1) ^ (i * (j + k)) • (J̃_M(w, y, z) * α²(x)) -
2 • ((-1) ^ ((j + k) * (i + l)) • J̃_M(y * z, α(w), α(x)))`
for all homogeneous elements `w ∈ ℳ l`, `x ∈ ℳ i`, `y ∈ ℳ j`, `z ∈ ℳ k`. -/
def SatisfiesMainSuperIdentity : Prop :=
  ∀ ⦃l i j k : ZMod 2⦄ ⦃w x y z : M⦄,
    w ∈ ℳ l → x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
      homSuperJacobian ℳ (l + i) j k
          (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) =
        HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w))
            (homSuperJacobian ℳ i j k x y z) +
          koszulSign i (j + k) •
            HomSuperalgebra.mul ℳ (homSuperJacobian ℳ l j k w y z)
              (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x)) -
          (2 : R) • (koszulSign (j + k) (i + l) •
            homSuperJacobian ℳ (j + k) l i
              (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ w) (HomSuperalgebra.twist ℳ x))

/-- Definitional unfolding of `SatisfiesMainSuperIdentity`. -/
theorem satisfiesMainSuperIdentity_def :
    SatisfiesMainSuperIdentity ℳ =
      ∀ ⦃l i j k : ZMod 2⦄ ⦃w x y z : M⦄,
        w ∈ ℳ l → x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          homSuperJacobian ℳ (l + i) j k
              (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) =
            HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w))
                (homSuperJacobian ℳ i j k x y z) +
              koszulSign i (j + k) •
                HomSuperalgebra.mul ℳ (homSuperJacobian ℳ l j k w y z)
                  (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x)) -
              (2 : R) • (koszulSign (j + k) (i + l) •
                homSuperJacobian ℳ (j + k) l i
                  (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ w)
                  (HomSuperalgebra.twist ℳ x)) := rfl

/-- Characterization of `SatisfiesMainSuperIdentity`. -/
@[simp, grind =]
theorem satisfiesMainSuperIdentity_iff :
    SatisfiesMainSuperIdentity ℳ ↔
      ∀ (l i j k : ZMod 2) (w x y z : M),
        w ∈ ℳ l → x ∈ ℳ i → y ∈ ℳ j → z ∈ ℳ k →
          homSuperJacobian ℳ (l + i) j k
              (HomSuperalgebra.mul ℳ w x) (HomSuperalgebra.twist ℳ y) (HomSuperalgebra.twist ℳ z) =
            HomSuperalgebra.mul ℳ (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ w))
                (homSuperJacobian ℳ i j k x y z) +
              koszulSign i (j + k) •
                HomSuperalgebra.mul ℳ (homSuperJacobian ℳ l j k w y z)
                  (HomSuperalgebra.twist ℳ (HomSuperalgebra.twist ℳ x)) -
              (2 : R) • (koszulSign (j + k) (i + l) •
                homSuperJacobian ℳ (j + k) l i
                  (HomSuperalgebra.mul ℳ y z) (HomSuperalgebra.twist ℳ w)
                  (HomSuperalgebra.twist ℳ x)) :=
  ⟨fun h _ _ _ _ _ _ _ _ hw hx hy hz ↦ h hw hx hy hz,
   fun h _ _ _ _ _ _ _ _ hw hx hy hz ↦ h _ _ _ _ _ _ _ _ hw hx hy hz⟩

end CoreDefinitions

/-- Remark 2.4 (`main.tex` lines 145–148): every Hom-Lie superalgebra is a Hom-Malcev
superalgebra. -/
@[instance_reducible]
def homLie_is_homMalcev {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [HomLieSuperalgebra R ℳ] :
    HomMalcevSuperalgebra R ℳ :=
  HomLieSuperalgebra.toHomMalcevSuperalgebra ℳ

end Papers.arxiv_1708_03349
