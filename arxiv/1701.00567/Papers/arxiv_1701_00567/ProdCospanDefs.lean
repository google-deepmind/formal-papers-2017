module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Morrison, David Penneys, "Monoidal
   categories enriched in braided monoidal categories", arXiv:1701.00567,
   https://arxiv.org/abs/1701.00567. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Braid.ArtinFaithfulness
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Representatives, Pushout Composition, and Free-Product Tensor of Cospans

Defines boundary-compatible cospan representatives `CospanRep`, equivalence classes `CospanHom`,
pushout composition `cospanComp`, and free-product tensor `cospanTensor` used to construct
`ProdCospan.{v, w}` in `Papers/arxiv-1701.00567/ProdCospan.lean`.

## Main declarations

- `Papers.arxiv_1701_00567.CospanRep`, `Papers.arxiv_1701_00567.CospanEquiv`,
  `Papers.arxiv_1701_00567.CospanHom`: cospans
  `FreeGroup (Fin m) →* FreeGroup (Fin k) ⧸ N ←* FreeGroup (Fin n)` preserving the outer
  boundary monodromy `orderedGenProd`, modulo boundary-preserving group isomorphisms.
- `Papers.arxiv_1701_00567.cospanComp`, `Papers.arxiv_1701_00567.cospanComp_id`,
  `Papers.arxiv_1701_00567.id_cospanComp`, `Papers.arxiv_1701_00567.cospanComp_assoc`:
  associative, unital composition of cospans via `Monoid.PushoutI`.
- `Papers.arxiv_1701_00567.cospanTensor`, `Papers.arxiv_1701_00567.id_tensorHom_id_cospan`,
  `Papers.arxiv_1701_00567.cospanTensor_comp`: functorial monoidal product of cospans via
  `Monoid.Coprod`.

## Source correspondence

- `enriched.tex`, Section 2.3 (`arXiv:1701.00567v1`), supporting
  the braided rigid tangle-like model for Lemma 2.6.
-/

public section

open Monoid (Coprod PushoutI)
open scoped Monoid.Coprod
open TauCeti.BraidGroup (orderedGenProd orderedGenProd_def)

namespace Papers.arxiv_1701_00567

/-! ### 1. Free-Group Helpers and Boundary Monodromy Products -/

section FreeGroupHelpers

/-- Universal eliminator `FreeGroup (Fin (m + n)) →* G` from homomorphisms on the `m`- and
`n`-generator blocks. -/
def freeGroupAddElim {m n : ℕ} {G : Type*} [Group G]
    (f : FreeGroup (Fin m) →* G) (g : FreeGroup (Fin n) →* G) : FreeGroup (Fin (m + n)) →* G :=
  FreeGroup.lift (Fin.addCases (fun i ↦ f (FreeGroup.of i)) (fun j ↦ g (FreeGroup.of j)))

@[simp] theorem freeGroupAddElim_of_castAdd {m n : ℕ} {G : Type*} [Group G]
    (f : FreeGroup (Fin m) →* G) (g : FreeGroup (Fin n) →* G) (i : Fin m) :
    freeGroupAddElim f g (FreeGroup.of (Fin.castAdd n i)) = f (FreeGroup.of i) := by
  simp [freeGroupAddElim]

@[simp] theorem freeGroupAddElim_of_natAdd {m n : ℕ} {G : Type*} [Group G]
    (f : FreeGroup (Fin m) →* G) (g : FreeGroup (Fin n) →* G) (j : Fin n) :
    freeGroupAddElim f g (FreeGroup.of (Fin.natAdd m j)) = g (FreeGroup.of j) := by
  simp [freeGroupAddElim]

@[simp] theorem freeGroupAddElim_comp_castAdd {m n : ℕ} {G : Type*} [Group G]
    (f : FreeGroup (Fin m) →* G) (g : FreeGroup (Fin n) →* G) :
    (freeGroupAddElim f g).comp (FreeGroup.map (Fin.castAdd n)) = f := by
  ext _; simp

@[simp] theorem freeGroupAddElim_comp_natAdd {m n : ℕ} {G : Type*} [Group G]
    (f : FreeGroup (Fin m) →* G) (g : FreeGroup (Fin n) →* G) :
    (freeGroupAddElim f g).comp (FreeGroup.map (Fin.natAdd m)) = g := by
  ext _; simp

/-- Extensionality for homomorphisms out of `FreeGroup (Fin (m + n))` via `castAdd` and `natAdd`
blocks. -/
theorem freeGroupAddElim_ext {m n : ℕ} {G : Type*} [Group G]
    {φ ψ : FreeGroup (Fin (m + n)) →* G}
    (hL : φ.comp (FreeGroup.map (Fin.castAdd n)) = ψ.comp (FreeGroup.map (Fin.castAdd n)))
    (hR : φ.comp (FreeGroup.map (Fin.natAdd m)) = ψ.comp (FreeGroup.map (Fin.natAdd m))) :
    φ = ψ :=
  FreeGroup.ext_hom _ _ (Fin.addCases (fun i ↦ DFunLike.congr_fun hL (FreeGroup.of i))
    (fun j ↦ DFunLike.congr_fun hR (FreeGroup.of j)))

/-- Left-block boundary monodromy element `orderedGenProd m` embedded into
`FreeGroup (Fin (m + n))`. -/
@[expose] def leftGenProd (m n : ℕ) : FreeGroup (Fin (m + n)) :=
  FreeGroup.map (Fin.castAdd n) (orderedGenProd m)

/-- Definitional equation for `leftGenProd`. -/
theorem leftGenProd_def (m n : ℕ) :
    leftGenProd m n = FreeGroup.map (Fin.castAdd n) (orderedGenProd m) := rfl

/-- Right-block boundary monodromy element `orderedGenProd n` embedded into
`FreeGroup (Fin (m + n))`. -/
@[expose] def rightGenProd (m n : ℕ) : FreeGroup (Fin (m + n)) :=
  FreeGroup.map (Fin.natAdd m) (orderedGenProd n)

/-- Definitional equation for `rightGenProd`. -/
theorem rightGenProd_def (m n : ℕ) :
    rightGenProd m n = FreeGroup.map (Fin.natAdd m) (orderedGenProd n) := rfl

private lemma finRange_add (m n : ℕ) : List.finRange (m + n) =
    (List.finRange m).map (Fin.castAdd n) ++ (List.finRange n).map (Fin.natAdd m) :=
  List.ext_getElem (by simp) fun i _ _ ↦ by
    simp only [List.getElem_finRange]
    by_cases him : i < m
    · rw [List.getElem_append_left (by simp [him]), List.getElem_map, List.getElem_finRange]; rfl
    · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_finRange]
      ext; simp [Nat.add_sub_cancel' (Nat.le_of_not_lt him)]

/-- Splitting of the boundary monodromy product `orderedGenProd (m + n)` into left and right
blocks. -/
theorem orderedGenProd_add (m n : ℕ) :
    orderedGenProd (m + n) = leftGenProd m n * rightGenProd m n := by
  rw [orderedGenProd_def, finRange_add, List.map_append, List.prod_append]
  simp only [leftGenProd, rightGenProd, orderedGenProd_def, map_list_prod, List.map_map]; rfl

/-- Evaluation of `freeGroupAddElim f g` on `orderedGenProd (m + n)`. -/
theorem freeGroupAddElim_orderedGenProd {m n : ℕ} {G : Type*} [Group G]
    (f : FreeGroup (Fin m) →* G) (g : FreeGroup (Fin n) →* G) :
    freeGroupAddElim f g (orderedGenProd (m + n)) =
      f (orderedGenProd m) * g (orderedGenProd n) := by
  rw [orderedGenProd_add, map_mul, leftGenProd, rightGenProd, ← MonoidHom.comp_apply,
    freeGroupAddElim_comp_castAdd, ← MonoidHom.comp_apply, freeGroupAddElim_comp_natAdd]

/-- `FreeGroup.freeGroupCongr (finCongr h)` preserves `orderedGenProd`. -/
theorem freeGroupCongr_finCongr_orderedGenProd {m n : ℕ} (h : m = n) :
    FreeGroup.freeGroupCongr (finCongr h) (orderedGenProd m) = orderedGenProd n := by
  cases h; simp

/-- Canonical quotient homomorphism from `FreeGroup (Fin n)` to its quotient by `⊥`. -/
abbrev mkBot {n : ℕ} : FreeGroup (Fin n) →* FreeGroup (Fin n) ⧸ (⊥ : Subgroup _) :=
  QuotientGroup.mk' ⊥

private def fgQuotBotEquiv (n : ℕ) :
    (FreeGroup (Fin n) ⧸ (⊥ : Subgroup (FreeGroup (Fin n)))) ≃* FreeGroup (Fin n) where
  toFun := QuotientGroup.quotientBot
  invFun := mkBot
  left_inv x := Quotient.inductionOn' x fun _ ↦ rfl
  right_inv _ := rfl
  map_mul' _ _ := map_mul _ _ _

@[simp] private lemma fgQuotBotEquiv_mk {n : ℕ} (w : FreeGroup (Fin n)) :
    fgQuotBotEquiv n (w : FreeGroup (Fin n) ⧸ (⊥ : Subgroup (FreeGroup (Fin n)))) = w := rfl

private lemma mkBot_injective {n : ℕ} : Function.Injective (@mkBot n) :=
  (fgQuotBotEquiv n).symm.injective

end FreeGroupHelpers

/-! ### 2. Cospan Representatives, Equivalence, and `CospanHom` -/

section CospanCategory

/-- A concrete representative of a cospan `FreeGroup (Fin m) →* H ←* FreeGroup (Fin n)` where
`H = FreeGroup (Fin k) ⧸ N` and the outer boundary monodromy element `orderedGenProd` agrees on
both ends. -/
structure CospanRep (m n : ℕ) : Type where
  /-- Number of generators of the presenting free group. -/
  k : ℕ
  /-- Normal subgroup of relations in `FreeGroup (Fin k)`. -/
  N : Subgroup (FreeGroup (Fin k))
  /-- Normality of `N`. -/
  normal : N.Normal
  /-- Left boundary homomorphism `FreeGroup (Fin m) →* FreeGroup (Fin k) ⧸ N`. -/
  left : FreeGroup (Fin m) →* FreeGroup (Fin k) ⧸ N
  /-- Right boundary homomorphism `FreeGroup (Fin n) →* FreeGroup (Fin k) ⧸ N`. -/
  right : FreeGroup (Fin n) →* FreeGroup (Fin k) ⧸ N
  /-- Boundary monodromy compatibility on the outer boundary loop `orderedGenProd`. -/
  boundary : left (orderedGenProd m) = right (orderedGenProd n)

scoped instance instNormalCospanRep {m n : ℕ} (c : CospanRep m n) : c.N.Normal := c.normal

/-- Quotient group `FreeGroup (Fin c.k) ⧸ c.N` presenting the apex of `c`. -/
abbrev CospanRep.Quot {m n : ℕ} (c : CospanRep m n) : Type := FreeGroup (Fin c.k) ⧸ c.N

/-- Equivalence of cospan representatives via a group isomorphism commuting with both boundary
homomorphisms. -/
def CospanEquiv {m n : ℕ} (c₁ c₂ : CospanRep m n) : Prop :=
  ∃ e : (FreeGroup (Fin c₁.k) ⧸ c₁.N) ≃* (FreeGroup (Fin c₂.k) ⧸ c₂.N),
    e.toMonoidHom.comp c₁.left = c₂.left ∧ e.toMonoidHom.comp c₁.right = c₂.right

@[simp] theorem cospanEquiv_iff {m n : ℕ} (c₁ c₂ : CospanRep m n) :
    CospanEquiv c₁ c₂ ↔ ∃ e : (FreeGroup (Fin c₁.k) ⧸ c₁.N) ≃* (FreeGroup (Fin c₂.k) ⧸ c₂.N),
      e.toMonoidHom.comp c₁.left = c₂.left ∧ e.toMonoidHom.comp c₁.right = c₂.right := Iff.rfl

theorem cospanEquiv_refl {m n : ℕ} (c : CospanRep m n) : CospanEquiv c c :=
  ⟨MulEquiv.refl _, MonoidHom.id_comp c.left, MonoidHom.id_comp c.right⟩

theorem cospanEquiv_symm {m n : ℕ} {c₁ c₂ : CospanRep m n} (h : CospanEquiv c₁ c₂) :
    CospanEquiv c₂ c₁ :=
  let ⟨e, hL, hR⟩ := h
  ⟨e.symm, MonoidHom.ext fun _ ↦ by simp [← hL], MonoidHom.ext fun _ ↦ by simp [← hR]⟩

theorem cospanEquiv_trans {m n : ℕ} {c₁ c₂ c₃ : CospanRep m n}
    (h₁₂ : CospanEquiv c₁ c₂) (h₂₃ : CospanEquiv c₂ c₃) : CospanEquiv c₁ c₃ :=
  let ⟨e₁₂, hL₁₂, hR₁₂⟩ := h₁₂; let ⟨e₂₃, hL₂₃, hR₂₃⟩ := h₂₃
  ⟨e₁₂.trans e₂₃, MonoidHom.ext fun _ ↦ by simp [← hL₁₂, ← hL₂₃],
    MonoidHom.ext fun _ ↦ by simp [← hR₁₂, ← hR₂₃]⟩

/-- Setoid of `CospanEquiv` on `CospanRep m n`. -/
@[expose] def cospanSetoid (m n : ℕ) : Setoid (CospanRep m n) where
  r := CospanEquiv; iseqv := ⟨cospanEquiv_refl, cospanEquiv_symm, cospanEquiv_trans⟩

/-- Equivalence classes of boundary-preserving cospans from `m` generators to `n` generators. -/
@[expose] def CospanHom (m n : ℕ) : Type := Quotient (cospanSetoid m n)

namespace CospanHom

/-- Canonical quotient map `CospanRep m n → CospanHom m n`. -/
@[expose] def mk {m n : ℕ} (c : CospanRep m n) : CospanHom m n := Quotient.mk (cospanSetoid m n) c

/-- Soundness for `CospanHom.mk`. -/
theorem sound {m n : ℕ} {c₁ c₂ : CospanRep m n} (h : CospanEquiv c₁ c₂) : mk c₁ = mk c₂ :=
  Quotient.sound h

/-- Exactness for `CospanHom.mk`. -/
theorem exact {m n : ℕ} {c₁ c₂ : CospanRep m n} (h : mk c₁ = mk c₂) : CospanEquiv c₁ c₂ :=
  Quotient.exact h

/-- Induction principle for `CospanHom`. -/
@[elab_as_elim] private theorem ind {m n : ℕ} {p : CospanHom m n → Prop}
    (h : ∀ c, p (mk c)) (q : CospanHom m n) : p q := Quotient.ind h q

end CospanHom

private noncomputable def repOfSurj {m n k : ℕ} {G : Type} [Group G] (π : FreeGroup (Fin k) →* G)
    (hπ : Function.Surjective π) (l : FreeGroup (Fin m) →* G) (r : FreeGroup (Fin n) →* G)
    (hbd : l (orderedGenProd m) = r (orderedGenProd n)) : CospanRep m n where
  k := k; N := π.ker; normal := π.normal_ker
  left := (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm.toMonoidHom.comp l
  right := (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm.toMonoidHom.comp r
  boundary := by simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hbd]

private lemma cospanEquiv_repOfSurj_of_mulEquiv {m n k : ℕ} {G : Type} [Group G]
    (π : FreeGroup (Fin k) →* G) (hπ : Function.Surjective π)
    (l : FreeGroup (Fin m) →* G) (r : FreeGroup (Fin n) →* G)
    (hbd : l (orderedGenProd m) = r (orderedGenProd n)) (c : CospanRep m n) (e : G ≃* c.Quot)
    (hL : e.toMonoidHom.comp l = c.left) (hR : e.toMonoidHom.comp r = c.right) :
    CospanEquiv (repOfSurj π hπ l r hbd) c :=
  let q := QuotientGroup.quotientKerEquivOfSurjective π hπ
  ⟨q.trans e,
    MonoidHom.ext fun x ↦ (congrArg e (q.apply_symm_apply (l x))).trans (DFunLike.congr_fun hL x),
    MonoidHom.ext fun y ↦ (congrArg e (q.apply_symm_apply (r y))).trans (DFunLike.congr_fun hR y)⟩

private lemma cospanEquiv_repOfSurj_congr {m n k₁ k₂ : ℕ} {G₁ G₂ : Type} [Group G₁] [Group G₂]
    (π₁ : FreeGroup (Fin k₁) →* G₁) (hπ₁ : Function.Surjective π₁)
    (l₁ : FreeGroup (Fin m) →* G₁) (r₁ : FreeGroup (Fin n) →* G₁)
    (hbd₁ : l₁ (orderedGenProd m) = r₁ (orderedGenProd n))
    (π₂ : FreeGroup (Fin k₂) →* G₂) (hπ₂ : Function.Surjective π₂)
    (l₂ : FreeGroup (Fin m) →* G₂) (r₂ : FreeGroup (Fin n) →* G₂)
    (hbd₂ : l₂ (orderedGenProd m) = r₂ (orderedGenProd n)) (e : G₁ ≃* G₂)
    (hL : e.toMonoidHom.comp l₁ = l₂) (hR : e.toMonoidHom.comp r₁ = r₂) :
    CospanEquiv (repOfSurj π₁ hπ₁ l₁ r₁ hbd₁) (repOfSurj π₂ hπ₂ l₂ r₂ hbd₂) :=
  let q₂ := QuotientGroup.quotientKerEquivOfSurjective π₂ hπ₂
  cospanEquiv_repOfSurj_of_mulEquiv π₁ hπ₁ l₁ r₁ hbd₁ _ (e.trans q₂.symm)
    (MonoidHom.ext fun x ↦ congrArg q₂.symm (DFunLike.congr_fun hL x))
    (MonoidHom.ext fun y ↦ congrArg q₂.symm (DFunLike.congr_fun hR y))

/-- Construct a `CospanRep` from a boundary-preserving free-group isomorphism. -/
abbrev isoRep {m n : ℕ} (φ : FreeGroup (Fin m) ≃* FreeGroup (Fin n))
    (hbd : φ (orderedGenProd m) = orderedGenProd n) : CospanRep m n where
  k := n; N := ⊥; normal := inferInstance; left := mkBot.comp φ.toMonoidHom; right := mkBot
  boundary := by simp [hbd]

/-- Identity cospan representative on `m` generators. -/
abbrev idRep (m : ℕ) : CospanRep m m := isoRep (MulEquiv.refl _) rfl

private lemma cospanEquiv_isoRep_iff {m n : ℕ} (φ₁ φ₂ : FreeGroup (Fin m) ≃* FreeGroup (Fin n))
    (h₁ : φ₁ (orderedGenProd m) = orderedGenProd n)
    (h₂ : φ₂ (orderedGenProd m) = orderedGenProd n) :
    CospanEquiv (isoRep φ₁ h₁) (isoRep φ₂ h₂) ↔ φ₁ = φ₂ := by
  refine ⟨fun ⟨e, hL, hR⟩ ↦ ?_, fun h ↦ h ▸ cospanEquiv_refl _⟩
  have he : ∀ y, e y = y := DFunLike.congr_fun
    (show e.toMonoidHom = MonoidHom.id _ from
      QuotientGroup.monoidHom_ext _ (by simpa [isoRep] using hR))
  ext x; exact mkBot_injective (by simpa [isoRep, he] using DFunLike.congr_fun hL x)

/-- Two free-group isomorphisms yield the same `CospanHom` iff they are equal. -/
theorem cospanHom_isoRep_eq_iff {m n : ℕ} (φ₁ φ₂ : FreeGroup (Fin m) ≃* FreeGroup (Fin n))
    (h₁ : φ₁ (orderedGenProd m) = orderedGenProd n)
    (h₂ : φ₂ (orderedGenProd m) = orderedGenProd n) :
    CospanHom.mk (isoRep φ₁ h₁) = CospanHom.mk (isoRep φ₂ h₂) ↔ φ₁ = φ₂ :=
  ⟨fun h ↦ (cospanEquiv_isoRep_iff _ _ _ _).mp (CospanHom.exact h),
   fun h ↦ CospanHom.sound ((cospanEquiv_isoRep_iff _ _ _ _).mpr h)⟩

end CospanCategory

/-! ### 3. Composition via `Monoid.PushoutI` -/

section CospanComposition

/-- Branch type for the `Bool`-indexed pushout amalgamating two cospan representatives. -/
abbrev compBranch {m n p : ℕ} (c₁ : CospanRep m n) (c₂ : CospanRep n p) (b : Bool) : Type :=
  Bool.rec c₂.Quot c₁.Quot b

/-- Group instance on the pushout branches `compBranch`. -/
instance instGroupCompBranch {m n p : ℕ}
    (c₁ : CospanRep m n) (c₂ : CospanRep n p) (b : Bool) : Group (compBranch c₁ c₂ b) :=
  Bool.rec (QuotientGroup.Quotient.group c₂.N) (QuotientGroup.Quotient.group c₁.N) b

/-- Amalgamation glue maps for composing `c₁` and `c₂` along the middle boundary. -/
@[expose] def compGlue {m n p : ℕ} (c₁ : CospanRep m n) (c₂ : CospanRep n p) (b : Bool) :
    FreeGroup (Fin n) →* compBranch c₁ c₂ b :=
  Bool.rec (motive := fun b ↦ FreeGroup (Fin n) →* compBranch c₁ c₂ b) c₂.left c₁.right b

/-- Pushout group amalgamating `c₁` and `c₂` along `FreeGroup (Fin n)`. -/
abbrev CompPushout {m n p : ℕ} (c₁ : CospanRep m n) (c₂ : CospanRep n p) : Type :=
  PushoutI (compGlue c₁ c₂)

/-- Inclusion of `c₁.Quot` into the pushout `CompPushout c₁ c₂`. -/
noncomputable def compOf₁ {m n p : ℕ} (c₁ : CospanRep m n) (c₂ : CospanRep n p) :
    c₁.Quot →* CompPushout c₁ c₂ :=
  PushoutI.of (φ := compGlue c₁ c₂) true

/-- Inclusion of `c₂.Quot` into the pushout `CompPushout c₁ c₂`. -/
noncomputable def compOf₂ {m n p : ℕ} (c₁ : CospanRep m n) (c₂ : CospanRep n p) :
    c₂.Quot →* CompPushout c₁ c₂ :=
  PushoutI.of (φ := compGlue c₁ c₂) false

/-- Universal property lift out of `CompPushout c₁ c₂`. -/
noncomputable def compPushoutLift {m n p : ℕ} {c₁ : CospanRep m n} {c₂ : CospanRep n p}
    {K : Type*} [Group K] (f₁ : c₁.Quot →* K) (f₂ : c₂.Quot →* K)
    (h : f₁.comp c₁.right = f₂.comp c₂.left) : CompPushout c₁ c₂ →* K :=
  PushoutI.lift (φ := compGlue c₁ c₂) (Bool.rec (motive := fun b ↦ compBranch c₁ c₂ b →* K) f₂ f₁)
    (f₁.comp c₁.right) (Bool.rec h.symm rfl)

@[simp] theorem compPushoutLift_of₁ {m n p : ℕ} {c₁ : CospanRep m n} {c₂ : CospanRep n p}
    {K : Type*} [Group K] (f₁ : c₁.Quot →* K) (f₂ : c₂.Quot →* K)
    (h : f₁.comp c₁.right = f₂.comp c₂.left) (x) :
    compPushoutLift f₁ f₂ h (compOf₁ c₁ c₂ x) = f₁ x :=
  PushoutI.lift_of (φ := compGlue c₁ c₂) _ _ _ (i := true) x

@[simp] theorem compPushoutLift_of₂ {m n p : ℕ} {c₁ : CospanRep m n} {c₂ : CospanRep n p}
    {K : Type*} [Group K] (f₁ : c₁.Quot →* K) (f₂ : c₂.Quot →* K)
    (h : f₁.comp c₁.right = f₂.comp c₂.left) (y) :
    compPushoutLift f₁ f₂ h (compOf₂ c₁ c₂ y) = f₂ y :=
  PushoutI.lift_of (φ := compGlue c₁ c₂) _ _ _ (i := false) y

/-- Extensionality for homomorphisms out of `CompPushout c₁ c₂`. -/
theorem compPushout_hom_ext {m n p : ℕ} {c₁ : CospanRep m n} {c₂ : CospanRep n p}
    {K : Type*} [Group K] {φ ψ : CompPushout c₁ c₂ →* K}
    (h₁ : φ.comp (compOf₁ c₁ c₂) = ψ.comp (compOf₁ c₁ c₂))
    (h₂ : φ.comp (compOf₂ c₁ c₂) = ψ.comp (compOf₂ c₁ c₂)) : φ = ψ :=
  PushoutI.hom_ext_nonempty (Bool.rec h₂ h₁)

/-- Amalgamation identity `compOf₁ c₁ c₂ (c₁.right z) = compOf₂ c₁ c₂ (c₂.left z)`. -/
theorem compOf₁_right_eq_compOf₂_left {m n p : ℕ} (c₁ : CospanRep m n)
    (c₂ : CospanRep n p) (z : FreeGroup (Fin n)) :
    compOf₁ c₁ c₂ (c₁.right z) = compOf₂ c₁ c₂ (c₂.left z) :=
  (PushoutI.of_apply_eq_base (compGlue c₁ c₂) true z).trans
    (PushoutI.of_apply_eq_base (compGlue c₁ c₂) false z).symm

private noncomputable def compSurjMap {m n p : ℕ} (c₁ : CospanRep m n) (c₂ : CospanRep n p) :
    FreeGroup (Fin (c₁.k + c₂.k)) →* CompPushout c₁ c₂ :=
  freeGroupAddElim ((compOf₁ c₁ c₂).comp (QuotientGroup.mk' c₁.N))
    ((compOf₂ c₁ c₂).comp (QuotientGroup.mk' c₂.N))

private lemma compSurjMap_surjective {m n p : ℕ} (c₁ : CospanRep m n) (c₂ : CospanRep n p) :
    Function.Surjective (compSurjMap c₁ c₂) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff]; intro x _
  have h₁ : ∀ g, ∃ w, compSurjMap c₁ c₂ w = compOf₁ c₁ c₂ g := fun g ↦
    let ⟨w, hw⟩ := QuotientGroup.mk'_surjective c₁.N g
    ⟨FreeGroup.map (Fin.castAdd c₂.k) w,
      hw ▸ DFunLike.congr_fun (freeGroupAddElim_comp_castAdd _ _) w⟩
  induction x using PushoutI.induction_on with
  | of b g => cases b with
    | false => obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective c₂.N g
               exact ⟨_, DFunLike.congr_fun (freeGroupAddElim_comp_natAdd _ _) w⟩
    | true => exact h₁ g
  | base z => rw [← PushoutI.of_apply_eq_base (compGlue c₁ c₂) true z]; exact h₁ _
  | mul _ _ hx hy => exact Subgroup.mul_mem _ (hx trivial) (hy trivial)

/-- Composite cospan representative of `c₁` and `c₂` via `CompPushout c₁ c₂`. -/
noncomputable def compRep {m n p : ℕ} (c₁ : CospanRep m n) (c₂ : CospanRep n p) :
    CospanRep m p :=
  repOfSurj (compSurjMap c₁ c₂) (compSurjMap_surjective c₁ c₂)
    ((compOf₁ c₁ c₂).comp c₁.left) ((compOf₂ c₁ c₂).comp c₂.right)
    (by simp only [MonoidHom.comp_apply, c₁.boundary, compOf₁_right_eq_compOf₂_left, c₂.boundary])

private noncomputable def compRepPushoutIso {m n p : ℕ} (c₁ : CospanRep m n)
    (c₂ : CospanRep n p) : (compRep c₁ c₂).Quot ≃* CompPushout c₁ c₂ :=
  QuotientGroup.quotientKerEquivOfSurjective (compSurjMap c₁ c₂) (compSurjMap_surjective c₁ c₂)

private lemma compRep_left {m n p : ℕ} (c₁ : CospanRep m n) (c₂ : CospanRep n p) (x) :
    (compRep c₁ c₂).left x = (compRepPushoutIso c₁ c₂).symm (compOf₁ c₁ c₂ (c₁.left x)) := rfl

private lemma compRep_right {m n p : ℕ} (c₁ : CospanRep m n) (c₂ : CospanRep n p) (z) :
    (compRep c₁ c₂).right z = (compRepPushoutIso c₁ c₂).symm (compOf₂ c₁ c₂ (c₂.right z)) := rfl

/-- Show `CospanEquiv (compRep c₁ c₂) c` via an isomorphism `CompPushout c₁ c₂ ≃* c.Quot`. -/
theorem cospanEquiv_compRep_of_mulEquiv {m n p : ℕ} {c₁ : CospanRep m n} {c₂ : CospanRep n p}
    {c : CospanRep m p} (e : CompPushout c₁ c₂ ≃* c.Quot)
    (hL : e.toMonoidHom.comp ((compOf₁ c₁ c₂).comp c₁.left) = c.left)
    (hR : e.toMonoidHom.comp ((compOf₂ c₁ c₂).comp c₂.right) = c.right) :
    CospanEquiv (compRep c₁ c₂) c :=
  cospanEquiv_repOfSurj_of_mulEquiv _ _ _ _ _ c e hL hR

/-- Congruence of `compRep` with respect to `CospanEquiv`. -/
theorem compRep_well_defined {m n p : ℕ} {c₁ c₁' : CospanRep m n} {c₂ c₂' : CospanRep n p}
    (h₁ : CospanEquiv c₁ c₁') (h₂ : CospanEquiv c₂ c₂') :
    CospanEquiv (compRep c₁ c₂) (compRep c₁' c₂') := by
  rcases h₁ with ⟨e₁, hL₁, hR₁⟩; rcases h₂ with ⟨e₂, hL₂, hR₂⟩
  let fwd := compPushoutLift ((compOf₁ c₁' c₂').comp e₁.toMonoidHom)
    ((compOf₂ c₁' c₂').comp e₂.toMonoidHom) (MonoidHom.ext fun z ↦
      (congrArg (compOf₁ c₁' c₂') (DFunLike.congr_fun hR₁ z)).trans
        ((compOf₁_right_eq_compOf₂_left c₁' c₂' z).trans
          (congrArg (compOf₂ c₁' c₂') (DFunLike.congr_fun hL₂ z).symm)))
  let bwd := compPushoutLift ((compOf₁ c₁ c₂).comp e₁.symm.toMonoidHom)
    ((compOf₂ c₁ c₂).comp e₂.symm.toMonoidHom) (MonoidHom.ext fun z ↦ by
      simp [← DFunLike.congr_fun hR₁ z, ← DFunLike.congr_fun hL₂ z, compOf₁_right_eq_compOf₂_left])
  exact cospanEquiv_repOfSurj_congr _ _ _ _ _ _ _ _ _ _ (MonoidHom.toMulEquiv fwd bwd
    (compPushout_hom_ext (by ext _; simp [fwd, bwd]) (by ext _; simp [fwd, bwd]))
    (compPushout_hom_ext (by ext _; simp [fwd, bwd]) (by ext _; simp [fwd, bwd])))
    (MonoidHom.ext fun _ ↦ by simp [fwd, ← hL₁]) (MonoidHom.ext fun _ ↦ by simp [fwd, ← hR₂])

/-- Composition of cospan morphisms via amalgamated free-product pushout. -/
@[expose] noncomputable def cospanComp {m n p : ℕ} :
    CospanHom m n → CospanHom n p → CospanHom m p :=
  Quotient.lift₂ (fun c₁ c₂ ↦ CospanHom.mk (compRep c₁ c₂))
    fun _ _ _ _ h₁ h₂ ↦ CospanHom.sound (compRep_well_defined h₁ h₂)

@[simp] theorem cospanComp_mk {m n p : ℕ} (c₁ : CospanRep m n) (c₂ : CospanRep n p) :
    cospanComp (CospanHom.mk c₁) (CospanHom.mk c₂) = CospanHom.mk (compRep c₁ c₂) := rfl

private lemma compRep_isoRep {m n p : ℕ} (c : CospanRep m n)
    (φ : FreeGroup (Fin n) ≃* FreeGroup (Fin p))
    (hbd : φ (orderedGenProd n) = orderedGenProd p) :
    CospanEquiv (compRep c (isoRep φ hbd)) ⟨c.k, c.N, c.normal, c.left,
      c.right.comp φ.symm.toMonoidHom, by simp [← hbd, c.boundary]⟩ := by
  let f₂ := c.right.comp (φ.symm.toMonoidHom.comp (fgQuotBotEquiv p).toMonoidHom)
  let fwd := compPushoutLift (c₁ := c) (c₂ := isoRep φ hbd) (MonoidHom.id _) f₂
    (MonoidHom.ext fun x ↦ by
      dsimp [f₂, isoRep]
      rw [fgQuotBotEquiv_mk (φ x), φ.symm_apply_apply])
  refine cospanEquiv_repOfSurj_of_mulEquiv _ _ _ _ _ _ (MonoidHom.toMulEquiv fwd
    (compOf₁ c (isoRep φ hbd)) (compPushout_hom_ext (by ext _; simp [fwd])
      (QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun w ↦ by
        dsimp; rw [compPushoutLift_of₂]
        change compOf₁ c (isoRep φ hbd) (c.right (φ.symm w)) = _
        rw [compOf₁_right_eq_compOf₂_left]; simp [isoRep]))) (by ext _; simp [fwd]))
    (MonoidHom.ext fun _ ↦ by simp [fwd]) (MonoidHom.ext fun w ↦ by
      change fwd (compOf₂ c (isoRep φ hbd) (mkBot w)) = _
      rw [compPushoutLift_of₂]; dsimp [f₂]; rfl)

private lemma isoRep_compRep {m n p : ℕ} (φ : FreeGroup (Fin m) ≃* FreeGroup (Fin n))
    (hbd : φ (orderedGenProd m) = orderedGenProd n) (c : CospanRep n p) :
    CospanEquiv (compRep (isoRep φ hbd) c) ⟨c.k, c.N, c.normal, c.left.comp φ.toMonoidHom,
      c.right, by simp [hbd, c.boundary]⟩ := by
  let f₁ := c.left.comp (fgQuotBotEquiv n).toMonoidHom
  let fwd := compPushoutLift (c₁ := isoRep φ hbd) (c₂ := c) f₁ (MonoidHom.id _)
    (MonoidHom.ext fun x ↦ by dsimp [f₁, isoRep]; rw [fgQuotBotEquiv_mk x])
  refine cospanEquiv_repOfSurj_of_mulEquiv _ _ _ _ _ _ (MonoidHom.toMulEquiv fwd
    (compOf₂ (isoRep φ hbd) c) (compPushout_hom_ext (QuotientGroup.monoidHom_ext _
      (MonoidHom.ext fun w ↦ by
        dsimp; rw [compPushoutLift_of₁]
        exact (compOf₁_right_eq_compOf₂_left (isoRep φ hbd) c w).symm))
      (by ext _; simp [fwd])) (by ext _; simp [fwd]))
    (MonoidHom.ext fun w ↦ by
      change fwd (compOf₁ (isoRep φ hbd) c (mkBot (φ w))) = _
      rw [compPushoutLift_of₁]; dsimp [f₁]; rfl) (MonoidHom.ext fun _ ↦ by simp [fwd])

/-- Composition of two isomorphism cospans corresponds to composing their free-group
isomorphisms. -/
theorem cospanComp_isoRep_isoRep {m n p : ℕ}
    (φ₁ : FreeGroup (Fin m) ≃* FreeGroup (Fin n))
    (h₁ : φ₁ (orderedGenProd m) = orderedGenProd n)
    (φ₂ : FreeGroup (Fin n) ≃* FreeGroup (Fin p))
    (h₂ : φ₂ (orderedGenProd n) = orderedGenProd p) :
    cospanComp (CospanHom.mk (isoRep φ₁ h₁)) (CospanHom.mk (isoRep φ₂ h₂)) =
      CospanHom.mk (isoRep (φ₁.trans φ₂) (by simp [h₁, h₂])) :=
  CospanHom.sound (cospanEquiv_trans (isoRep_compRep φ₁ h₁ (isoRep φ₂ h₂))
    ⟨MulEquiv.refl _, MonoidHom.ext fun _ ↦ by simp, MonoidHom.id_comp _⟩)

/-- Right identity law for `cospanComp`. -/
theorem cospanComp_id {m n : ℕ} (f : CospanHom m n) :
    cospanComp f (CospanHom.mk (idRep n)) = f :=
  CospanHom.ind (fun c ↦ CospanHom.sound (compRep_isoRep c (MulEquiv.refl _) rfl)) f

/-- Left identity law for `cospanComp`. -/
theorem id_cospanComp {m n : ℕ} (f : CospanHom m n) :
    cospanComp (CospanHom.mk (idRep m)) f = f :=
  CospanHom.ind (fun c ↦ CospanHom.sound (isoRep_compRep (MulEquiv.refl _) rfl c)) f

/-- Associativity of `cospanComp`. -/
theorem cospanComp_assoc {m n p q : ℕ}
    (f : CospanHom m n) (g : CospanHom n p) (h : CospanHom p q) :
    cospanComp (cospanComp f g) h = cospanComp f (cospanComp g h) := by
  refine CospanHom.ind (fun c₁ ↦ CospanHom.ind (fun c₂ ↦ CospanHom.ind (fun c₃ ↦ ?_) h) g) f
  simp only [cospanComp_mk]
  let e₁₂ := compRepPushoutIso c₁ c₂; let e₂₃ := compRepPushoutIso c₂ c₃
  let p₁₂ := compPushoutLift (compOf₁ c₁ (compRep c₂ c₃))
    ((compOf₂ c₁ (compRep c₂ c₃)).comp (e₂₃.symm.toMonoidHom.comp (compOf₁ c₂ c₃)))
    (MonoidHom.ext (compOf₁_right_eq_compOf₂_left c₁ (compRep c₂ c₃)))
  let fwd := compPushoutLift (p₁₂.comp e₁₂.toMonoidHom)
    ((compOf₂ c₁ (compRep c₂ c₃)).comp (e₂₃.symm.toMonoidHom.comp (compOf₂ c₂ c₃)))
    (MonoidHom.ext fun _ ↦ by simp [p₁₂, e₁₂, compRep_right, compOf₁_right_eq_compOf₂_left])
  let p₂₃ := compPushoutLift
    ((compOf₁ (compRep c₁ c₂) c₃).comp (e₁₂.symm.toMonoidHom.comp (compOf₂ c₁ c₂)))
    (compOf₂ (compRep c₁ c₂) c₃)
    (MonoidHom.ext (compOf₁_right_eq_compOf₂_left (compRep c₁ c₂) c₃))
  let bwd := compPushoutLift
    ((compOf₁ (compRep c₁ c₂) c₃).comp (e₁₂.symm.toMonoidHom.comp (compOf₁ c₁ c₂)))
    (p₂₃.comp e₂₃.toMonoidHom)
    (MonoidHom.ext fun _ ↦ by simp [p₂₃, e₂₃, compRep_left, ← compOf₁_right_eq_compOf₂_left])
  have h12 : bwd.comp p₁₂ = (compOf₁ (compRep c₁ c₂) c₃).comp e₁₂.symm.toMonoidHom :=
    compPushout_hom_ext (by ext _; simp [bwd, p₁₂]) (by ext _; simp [bwd, p₁₂, p₂₃, e₁₂, e₂₃])
  have h23 : fwd.comp p₂₃ = (compOf₂ c₁ (compRep c₂ c₃)).comp e₂₃.symm.toMonoidHom :=
    compPushout_hom_ext (by ext _; simp [fwd, p₂₃, p₁₂, e₁₂, e₂₃]) (by ext _; simp [fwd, p₂₃])
  exact CospanHom.sound (cospanEquiv_repOfSurj_congr _ _ _ _ _ _ _ _ _ _ (MonoidHom.toMulEquiv fwd
    bwd (compPushout_hom_ext (MonoidHom.ext fun x ↦ by
      rw [← e₁₂.symm_apply_apply x]; simpa [fwd, e₁₂] using DFunLike.congr_fun h12 (e₁₂ x))
      (by ext _; simp [fwd, bwd, p₂₃, e₂₃]))
    (compPushout_hom_ext (by ext _; simp [fwd, bwd, p₁₂, e₁₂]) (MonoidHom.ext fun y ↦ by
      rw [← e₂₃.symm_apply_apply y]; simpa [bwd, e₂₃] using DFunLike.congr_fun h23 (e₂₃ y))))
    (MonoidHom.ext fun _ ↦ by simp [fwd, p₁₂, e₁₂, compRep_left])
    (MonoidHom.ext fun _ ↦ by simp [fwd, e₂₃, compRep_right]))

/-- Commutation criterion for `cospanComp` with boundary-preserving isomorphism cospans. -/
theorem cospanComp_iso_comm {m₁ n₁ m₂ n₂ : ℕ} {c₁ : CospanRep m₁ n₁} {c₂ : CospanRep m₂ n₂}
    {φ₁ : FreeGroup (Fin m₁) ≃* FreeGroup (Fin m₂)}
    {h₁ : φ₁ (orderedGenProd m₁) = orderedGenProd m₂}
    {φ₂ : FreeGroup (Fin n₁) ≃* FreeGroup (Fin n₂)}
    {h₂ : φ₂ (orderedGenProd n₁) = orderedGenProd n₂}
    (e : c₂.Quot ≃* c₁.Quot)
    (hL : e.toMonoidHom.comp (c₂.left.comp φ₁.toMonoidHom) = c₁.left)
    (hR : e.toMonoidHom.comp c₂.right = c₁.right.comp φ₂.symm.toMonoidHom) :
    cospanComp (CospanHom.mk c₁) (CospanHom.mk (isoRep φ₂ h₂)) =
      cospanComp (CospanHom.mk (isoRep φ₁ h₁)) (CospanHom.mk c₂) :=
  CospanHom.sound (cospanEquiv_trans (compRep_isoRep c₁ φ₂ h₂)
    (cospanEquiv_symm (cospanEquiv_trans (isoRep_compRep φ₁ h₁ c₂) ⟨e, hL, hR⟩)))

end CospanComposition

/-! ### 4. Tensor Product of Cospans via Free Product -/

section CospanTensor

private def tensorSurjMap {m₁ n₁ m₂ n₂ : ℕ} (c₁ : CospanRep m₁ n₁) (c₂ : CospanRep m₂ n₂) :
    FreeGroup (Fin (c₁.k + c₂.k)) →* (c₁.Quot ∗ c₂.Quot) :=
  freeGroupAddElim (Coprod.inl.comp (QuotientGroup.mk' c₁.N))
    (Coprod.inr.comp (QuotientGroup.mk' c₂.N))

private lemma tensorSurjMap_surjective {m₁ n₁ m₂ n₂ : ℕ} (c₁ : CospanRep m₁ n₁)
    (c₂ : CospanRep m₂ n₂) : Function.Surjective (tensorSurjMap c₁ c₂) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff]; intro x _
  induction x using Coprod.induction_on with
  | inl g₁ => obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective c₁.N g₁
              exact ⟨_, DFunLike.congr_fun (freeGroupAddElim_comp_castAdd _ _) w⟩
  | inr g₂ => obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective c₂.N g₂
              exact ⟨_, DFunLike.congr_fun (freeGroupAddElim_comp_natAdd _ _) w⟩
  | mul _ _ hx hy => exact Subgroup.mul_mem _ (hx trivial) (hy trivial)

/-- Monoidal product of two cospan representatives via the free product of their apex groups. -/
noncomputable def tensorRep {m₁ n₁ m₂ n₂ : ℕ} (c₁ : CospanRep m₁ n₁)
    (c₂ : CospanRep m₂ n₂) : CospanRep (m₁ + m₂) (n₁ + n₂) :=
  repOfSurj (tensorSurjMap c₁ c₂) (tensorSurjMap_surjective c₁ c₂)
    (freeGroupAddElim (Coprod.inl.comp c₁.left) (Coprod.inr.comp c₂.left))
    (freeGroupAddElim (Coprod.inl.comp c₁.right) (Coprod.inr.comp c₂.right))
    (by rw [freeGroupAddElim_orderedGenProd, freeGroupAddElim_orderedGenProd]
        simp [c₁.boundary, c₂.boundary])

/-- Canonical isomorphism between `(tensorRep c₁ c₂).Quot` and the free product
`c₁.Quot ∗ c₂.Quot`. -/
noncomputable def tensorRepCoprodIso {m₁ n₁ m₂ n₂ : ℕ} (c₁ : CospanRep m₁ n₁)
    (c₂ : CospanRep m₂ n₂) : (tensorRep c₁ c₂).Quot ≃* (c₁.Quot ∗ c₂.Quot) :=
  QuotientGroup.quotientKerEquivOfSurjective
    (tensorSurjMap c₁ c₂) (tensorSurjMap_surjective c₁ c₂)

theorem tensorRep_left_castAdd {m₁ n₁ m₂ n₂ : ℕ} (c₁ : CospanRep m₁ n₁)
    (c₂ : CospanRep m₂ n₂) (x : FreeGroup (Fin m₁)) :
    (tensorRep c₁ c₂).left (FreeGroup.map (Fin.castAdd m₂) x) =
      (tensorRepCoprodIso c₁ c₂).symm (Coprod.inl (c₁.left x)) :=
  congrArg (tensorRepCoprodIso c₁ c₂).symm
    (DFunLike.congr_fun (freeGroupAddElim_comp_castAdd _ _) x)

theorem tensorRep_left_natAdd {m₁ n₁ m₂ n₂ : ℕ} (c₁ : CospanRep m₁ n₁)
    (c₂ : CospanRep m₂ n₂) (y : FreeGroup (Fin m₂)) :
    (tensorRep c₁ c₂).left (FreeGroup.map (Fin.natAdd m₁) y) =
      (tensorRepCoprodIso c₁ c₂).symm (Coprod.inr (c₂.left y)) :=
  congrArg (tensorRepCoprodIso c₁ c₂).symm
    (DFunLike.congr_fun (freeGroupAddElim_comp_natAdd _ _) y)

theorem tensorRep_right_castAdd {m₁ n₁ m₂ n₂ : ℕ} (c₁ : CospanRep m₁ n₁)
    (c₂ : CospanRep m₂ n₂) (x : FreeGroup (Fin n₁)) :
    (tensorRep c₁ c₂).right (FreeGroup.map (Fin.castAdd n₂) x) =
      (tensorRepCoprodIso c₁ c₂).symm (Coprod.inl (c₁.right x)) :=
  congrArg (tensorRepCoprodIso c₁ c₂).symm
    (DFunLike.congr_fun (freeGroupAddElim_comp_castAdd _ _) x)

theorem tensorRep_right_natAdd {m₁ n₁ m₂ n₂ : ℕ} (c₁ : CospanRep m₁ n₁)
    (c₂ : CospanRep m₂ n₂) (y : FreeGroup (Fin n₂)) :
    (tensorRep c₁ c₂).right (FreeGroup.map (Fin.natAdd n₁) y) =
      (tensorRepCoprodIso c₁ c₂).symm (Coprod.inr (c₂.right y)) :=
  congrArg (tensorRepCoprodIso c₁ c₂).symm
    (DFunLike.congr_fun (freeGroupAddElim_comp_natAdd _ _) y)

@[simp] theorem tensorRep_left_of_castAdd {m₁ n₁ m₂ n₂ : ℕ} (c₁ : CospanRep m₁ n₁)
    (c₂ : CospanRep m₂ n₂) (i : Fin m₁) :
    (tensorRep c₁ c₂).left (FreeGroup.of (Fin.castAdd m₂ i)) =
      (tensorRepCoprodIso c₁ c₂).symm (Coprod.inl (c₁.left (FreeGroup.of i))) :=
  tensorRep_left_castAdd c₁ c₂ (FreeGroup.of i)

@[simp] theorem tensorRep_left_of_natAdd {m₁ n₁ m₂ n₂ : ℕ} (c₁ : CospanRep m₁ n₁)
    (c₂ : CospanRep m₂ n₂) (j : Fin m₂) :
    (tensorRep c₁ c₂).left (FreeGroup.of (Fin.natAdd m₁ j)) =
      (tensorRepCoprodIso c₁ c₂).symm (Coprod.inr (c₂.left (FreeGroup.of j))) :=
  tensorRep_left_natAdd c₁ c₂ (FreeGroup.of j)

@[simp] theorem tensorRep_right_of_castAdd {m₁ n₁ m₂ n₂ : ℕ} (c₁ : CospanRep m₁ n₁)
    (c₂ : CospanRep m₂ n₂) (i : Fin n₁) :
    (tensorRep c₁ c₂).right (FreeGroup.of (Fin.castAdd n₂ i)) =
      (tensorRepCoprodIso c₁ c₂).symm (Coprod.inl (c₁.right (FreeGroup.of i))) :=
  tensorRep_right_castAdd c₁ c₂ (FreeGroup.of i)

@[simp] theorem tensorRep_right_of_natAdd {m₁ n₁ m₂ n₂ : ℕ} (c₁ : CospanRep m₁ n₁)
    (c₂ : CospanRep m₂ n₂) (j : Fin n₂) :
    (tensorRep c₁ c₂).right (FreeGroup.of (Fin.natAdd n₁ j)) =
      (tensorRepCoprodIso c₁ c₂).symm (Coprod.inr (c₂.right (FreeGroup.of j))) :=
  tensorRep_right_natAdd c₁ c₂ (FreeGroup.of j)

/-- Congruence of `tensorRep` with respect to `CospanEquiv`. -/
theorem tensorRep_well_defined {m₁ n₁ m₂ n₂ : ℕ} {c₁ c₁' : CospanRep m₁ n₁}
    {c₂ c₂' : CospanRep m₂ n₂} (h₁ : CospanEquiv c₁ c₁') (h₂ : CospanEquiv c₂ c₂') :
    CospanEquiv (tensorRep c₁ c₂) (tensorRep c₁' c₂') := by
  rcases h₁ with ⟨e₁, hL₁, hR₁⟩; rcases h₂ with ⟨e₂, hL₂, hR₂⟩
  exact cospanEquiv_repOfSurj_congr _ _ _ _ _ _ _ _ _ _ (MulEquiv.coprodCongr e₁ e₂)
    (freeGroupAddElim_ext (FreeGroup.ext_hom _ _ fun _ ↦ by simp [← hL₁])
      (FreeGroup.ext_hom _ _ fun _ ↦ by simp [← hL₂]))
    (freeGroupAddElim_ext (FreeGroup.ext_hom _ _ fun _ ↦ by simp [← hR₁])
      (FreeGroup.ext_hom _ _ fun _ ↦ by simp [← hR₂]))

/-- Monoidal product of cospan morphisms via the free product of groups. -/
@[expose] noncomputable def cospanTensor {m₁ n₁ m₂ n₂ : ℕ} :
    CospanHom m₁ n₁ → CospanHom m₂ n₂ → CospanHom (m₁ + m₂) (n₁ + n₂) :=
  Quotient.lift₂ (fun c₁ c₂ ↦ CospanHom.mk (tensorRep c₁ c₂))
    fun _ _ _ _ h₁ h₂ ↦ CospanHom.sound (tensorRep_well_defined h₁ h₂)

@[simp] theorem cospanTensor_mk {m₁ n₁ m₂ n₂ : ℕ} (c₁ : CospanRep m₁ n₁)
    (c₂ : CospanRep m₂ n₂) :
    cospanTensor (CospanHom.mk c₁) (CospanHom.mk c₂) = CospanHom.mk (tensorRep c₁ c₂) := rfl

private lemma tensorMulEquiv_aux {a b c d : ℕ}
    (φ₁ : FreeGroup (Fin a) ≃* FreeGroup (Fin b))
    (φ₂ : FreeGroup (Fin c) ≃* FreeGroup (Fin d)) :
    (freeGroupAddElim ((FreeGroup.map (Fin.castAdd c)).comp φ₁.symm.toMonoidHom)
        ((FreeGroup.map (Fin.natAdd a)).comp φ₂.symm.toMonoidHom)).comp
      (freeGroupAddElim ((FreeGroup.map (Fin.castAdd d)).comp φ₁.toMonoidHom)
        ((FreeGroup.map (Fin.natAdd b)).comp φ₂.toMonoidHom)) = MonoidHom.id _ :=
  freeGroupAddElim_ext (FreeGroup.ext_hom _ _ fun _ ↦ by simp [← MonoidHom.comp_apply])
    (FreeGroup.ext_hom _ _ fun _ ↦ by simp [← MonoidHom.comp_apply])

/-- Block-diagonal product of two free-group isomorphisms. -/
def tensorMulEquiv {m₁ n₁ m₂ n₂ : ℕ}
    (φ₁ : FreeGroup (Fin m₁) ≃* FreeGroup (Fin n₁))
    (φ₂ : FreeGroup (Fin m₂) ≃* FreeGroup (Fin n₂)) :
    FreeGroup (Fin (m₁ + m₂)) ≃* FreeGroup (Fin (n₁ + n₂)) :=
  MonoidHom.toMulEquiv (freeGroupAddElim ((FreeGroup.map (Fin.castAdd n₂)).comp φ₁.toMonoidHom)
      ((FreeGroup.map (Fin.natAdd n₁)).comp φ₂.toMonoidHom))
    (freeGroupAddElim ((FreeGroup.map (Fin.castAdd m₂)).comp φ₁.symm.toMonoidHom)
      ((FreeGroup.map (Fin.natAdd m₁)).comp φ₂.symm.toMonoidHom))
    (tensorMulEquiv_aux φ₁ φ₂) (tensorMulEquiv_aux φ₁.symm φ₂.symm)

theorem tensorMulEquiv_castAdd {m₁ n₁ m₂ n₂ : ℕ}
    (φ₁ : FreeGroup (Fin m₁) ≃* FreeGroup (Fin n₁))
    (φ₂ : FreeGroup (Fin m₂) ≃* FreeGroup (Fin n₂)) (w : FreeGroup (Fin m₁)) :
    tensorMulEquiv φ₁ φ₂ (FreeGroup.map (Fin.castAdd m₂) w) =
      FreeGroup.map (Fin.castAdd n₂) (φ₁ w) :=
  DFunLike.congr_fun (freeGroupAddElim_comp_castAdd _ _) w

theorem tensorMulEquiv_natAdd {m₁ n₁ m₂ n₂ : ℕ}
    (φ₁ : FreeGroup (Fin m₁) ≃* FreeGroup (Fin n₁))
    (φ₂ : FreeGroup (Fin m₂) ≃* FreeGroup (Fin n₂)) (w : FreeGroup (Fin m₂)) :
    tensorMulEquiv φ₁ φ₂ (FreeGroup.map (Fin.natAdd m₁) w) =
      FreeGroup.map (Fin.natAdd n₁) (φ₂ w) :=
  DFunLike.congr_fun (freeGroupAddElim_comp_natAdd _ _) w

theorem tensorMulEquiv_of_castAdd {m₁ n₁ m₂ n₂ : ℕ}
    (φ₁ : FreeGroup (Fin m₁) ≃* FreeGroup (Fin n₁))
    (φ₂ : FreeGroup (Fin m₂) ≃* FreeGroup (Fin n₂)) (i : Fin m₁) :
    tensorMulEquiv φ₁ φ₂ (FreeGroup.of (Fin.castAdd m₂ i)) =
      FreeGroup.map (Fin.castAdd n₂) (φ₁ (FreeGroup.of i)) :=
  tensorMulEquiv_castAdd φ₁ φ₂ (FreeGroup.of i)

theorem tensorMulEquiv_of_natAdd {m₁ n₁ m₂ n₂ : ℕ}
    (φ₁ : FreeGroup (Fin m₁) ≃* FreeGroup (Fin n₁))
    (φ₂ : FreeGroup (Fin m₂) ≃* FreeGroup (Fin n₂)) (j : Fin m₂) :
    tensorMulEquiv φ₁ φ₂ (FreeGroup.of (Fin.natAdd m₁ j)) =
      FreeGroup.map (Fin.natAdd n₁) (φ₂ (FreeGroup.of j)) :=
  tensorMulEquiv_natAdd φ₁ φ₂ (FreeGroup.of j)

theorem tensorMulEquiv_refl (m n : ℕ) :
    tensorMulEquiv (MulEquiv.refl (FreeGroup (Fin m))) (MulEquiv.refl (FreeGroup (Fin n))) =
      MulEquiv.refl _ :=
  MulEquiv.toMonoidHom_injective (freeGroupAddElim_ext
    (FreeGroup.ext_hom _ _ fun _ ↦ by simp [tensorMulEquiv])
    (FreeGroup.ext_hom _ _ fun _ ↦ by simp [tensorMulEquiv]))

theorem tensorMulEquiv_trans {m₁ n₁ k₁ m₂ n₂ k₂ : ℕ}
    (φ₁ : FreeGroup (Fin m₁) ≃* FreeGroup (Fin n₁))
    (ψ₁ : FreeGroup (Fin n₁) ≃* FreeGroup (Fin k₁))
    (φ₂ : FreeGroup (Fin m₂) ≃* FreeGroup (Fin n₂))
    (ψ₂ : FreeGroup (Fin n₂) ≃* FreeGroup (Fin k₂)) :
    (tensorMulEquiv φ₁ φ₂).trans (tensorMulEquiv ψ₁ ψ₂) =
      tensorMulEquiv (φ₁.trans ψ₁) (φ₂.trans ψ₂) :=
  MulEquiv.toMonoidHom_injective (freeGroupAddElim_ext
    (FreeGroup.ext_hom _ _ fun _ ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
        tensorMulEquiv_castAdd])
    (FreeGroup.ext_hom _ _ fun _ ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
        tensorMulEquiv_natAdd]))

theorem tensorMulEquiv_orderedGenProd {m₁ n₁ m₂ n₂ : ℕ}
    (φ₁ : FreeGroup (Fin m₁) ≃* FreeGroup (Fin n₁))
    (h₁ : φ₁ (orderedGenProd m₁) = orderedGenProd n₁)
    (φ₂ : FreeGroup (Fin m₂) ≃* FreeGroup (Fin n₂))
    (h₂ : φ₂ (orderedGenProd m₂) = orderedGenProd n₂) :
    tensorMulEquiv φ₁ φ₂ (orderedGenProd (m₁ + m₂)) = orderedGenProd (n₁ + n₂) := by
  change freeGroupAddElim _ _ (orderedGenProd (m₁ + m₂)) = orderedGenProd (n₁ + n₂)
  rw [freeGroupAddElim_orderedGenProd, orderedGenProd_add, leftGenProd, rightGenProd]
  simp [h₁, h₂]

private lemma tensorRep_isoRep {m₁ n₁ m₂ n₂ : ℕ}
    (φ₁ : FreeGroup (Fin m₁) ≃* FreeGroup (Fin n₁))
    (h₁ : φ₁ (orderedGenProd m₁) = orderedGenProd n₁)
    (φ₂ : FreeGroup (Fin m₂) ≃* FreeGroup (Fin n₂))
    (h₂ : φ₂ (orderedGenProd m₂) = orderedGenProd n₂) :
    CospanEquiv (tensorRep (isoRep φ₁ h₁) (isoRep φ₂ h₂))
      (isoRep (tensorMulEquiv φ₁ φ₂) (tensorMulEquiv_orderedGenProd φ₁ h₁ φ₂ h₂)) := by
  let fwd := Coprod.lift
    (mkBot.comp ((FreeGroup.map (Fin.castAdd n₂)).comp (fgQuotBotEquiv n₁).toMonoidHom))
    (mkBot.comp ((FreeGroup.map (Fin.natAdd n₁)).comp (fgQuotBotEquiv n₂).toMonoidHom))
  let bwd : (FreeGroup (Fin (n₁ + n₂)) ⧸ (⊥ : Subgroup _)) →*
      ((FreeGroup (Fin n₁) ⧸ (⊥ : Subgroup _)) ∗
        (FreeGroup (Fin n₂) ⧸ (⊥ : Subgroup _))) :=
    (freeGroupAddElim (Coprod.inl.comp (mkBot (n := n₁)))
      (Coprod.inr.comp (mkBot (n := n₂)))).comp (fgQuotBotEquiv (n₁ + n₂)).toMonoidHom
  refine cospanEquiv_repOfSurj_of_mulEquiv _ _ _ _ _ _ (MonoidHom.toMulEquiv fwd bwd
    (Coprod.hom_ext
      (QuotientGroup.monoidHom_ext _ <| FreeGroup.ext_hom _ _ fun (i : Fin n₁) ↦ by
        dsimp [fwd, bwd]; rw [fgQuotBotEquiv_mk]; simp)
      (QuotientGroup.monoidHom_ext _ <| FreeGroup.ext_hom _ _ fun (j : Fin n₂) ↦ by
        dsimp [fwd, bwd]; rw [fgQuotBotEquiv_mk]; simp))
    (QuotientGroup.monoidHom_ext _ <| freeGroupAddElim_ext
      (FreeGroup.ext_hom _ _ fun _ ↦ by simp [fwd, bwd])
      (FreeGroup.ext_hom _ _ fun _ ↦ by simp [fwd, bwd])))
    (freeGroupAddElim_ext (FreeGroup.ext_hom _ _ fun _ ↦ by simp [fwd, tensorMulEquiv])
      (FreeGroup.ext_hom _ _ fun _ ↦ by simp [fwd, tensorMulEquiv]))
    (freeGroupAddElim_ext (FreeGroup.ext_hom _ _ fun _ ↦ by simp [fwd])
      (FreeGroup.ext_hom _ _ fun _ ↦ by simp [fwd]))

/-- Monoidal product of two isomorphism cospans corresponds to `tensorMulEquiv`. -/
theorem cospanTensor_isoRep_isoRep {m₁ n₁ m₂ n₂ : ℕ}
    (φ₁ : FreeGroup (Fin m₁) ≃* FreeGroup (Fin n₁))
    (h₁ : φ₁ (orderedGenProd m₁) = orderedGenProd n₁)
    (φ₂ : FreeGroup (Fin m₂) ≃* FreeGroup (Fin n₂))
    (h₂ : φ₂ (orderedGenProd m₂) = orderedGenProd n₂) :
    cospanTensor (CospanHom.mk (isoRep φ₁ h₁)) (CospanHom.mk (isoRep φ₂ h₂)) =
      CospanHom.mk (isoRep (tensorMulEquiv φ₁ φ₂) (tensorMulEquiv_orderedGenProd φ₁ h₁ φ₂ h₂)) :=
  CospanHom.sound (tensorRep_isoRep φ₁ h₁ φ₂ h₂)

/-- Tensor of two identity cospans equals the identity cospan on `m + n`. -/
theorem id_tensorHom_id_cospan (m n : ℕ) :
    cospanTensor (CospanHom.mk (idRep m)) (CospanHom.mk (idRep n)) =
      CospanHom.mk (idRep (m + n)) := by
  rw [cospanTensor_isoRep_isoRep _ rfl _ rfl, cospanHom_isoRep_eq_iff _ _ _ rfl]
  exact tensorMulEquiv_refl m n

/-- Functorial interchange law for `cospanComp` and `cospanTensor`. -/
theorem cospanTensor_comp {m₁ n₁ q₁ m₂ n₂ q₂ : ℕ} (f₁ : CospanHom m₁ n₁) (f₂ : CospanHom m₂ n₂)
    (g₁ : CospanHom n₁ q₁) (g₂ : CospanHom n₂ q₂) :
    cospanComp (cospanTensor f₁ f₂) (cospanTensor g₁ g₂) =
      cospanTensor (cospanComp f₁ g₁) (cospanComp f₂ g₂) := by
  refine CospanHom.ind (fun c₁ ↦ CospanHom.ind (fun c₂ ↦
    CospanHom.ind (fun d₁ ↦ CospanHom.ind (fun d₂ ↦ ?_) g₂) g₁) f₂) f₁
  simp only [cospanTensor_mk, cospanComp_mk]
  let cT := tensorRep c₁ c₂; let dT := tensorRep d₁ d₂
  let eTc := tensorRepCoprodIso c₁ c₂; let eTd := tensorRepCoprodIso d₁ d₂
  let map₁ := compPushoutLift ((compOf₁ cT dT).comp (eTc.symm.toMonoidHom.comp Coprod.inl))
    ((compOf₂ cT dT).comp (eTd.symm.toMonoidHom.comp Coprod.inl)) (MonoidHom.ext fun x ↦ by
      dsimp [eTc, eTd, cT, dT]; rw [← tensorRep_right_castAdd, ← tensorRep_left_castAdd]
      exact compOf₁_right_eq_compOf₂_left _ _ _)
  let map₂ := compPushoutLift ((compOf₁ cT dT).comp (eTc.symm.toMonoidHom.comp Coprod.inr))
    ((compOf₂ cT dT).comp (eTd.symm.toMonoidHom.comp Coprod.inr)) (MonoidHom.ext fun x ↦ by
      dsimp [eTc, eTd, cT, dT]; rw [← tensorRep_right_natAdd, ← tensorRep_left_natAdd]
      exact compOf₁_right_eq_compOf₂_left _ _ _)
  let fwd := compPushoutLift ((Coprod.map (compOf₁ c₁ d₁) (compOf₁ c₂ d₂)).comp eTc.toMonoidHom)
    ((Coprod.map (compOf₂ c₁ d₁) (compOf₂ c₂ d₂)).comp eTd.toMonoidHom) (freeGroupAddElim_ext
      (FreeGroup.ext_hom _ _ fun _ ↦ by simp [eTc, eTd, compOf₁_right_eq_compOf₂_left])
      (FreeGroup.ext_hom _ _ fun _ ↦ by simp [eTc, eTd, compOf₁_right_eq_compOf₂_left]))
  let bwd := Coprod.lift map₁ map₂
  have hb₁ : bwd.comp (Coprod.map (compOf₁ c₁ d₁) (compOf₁ c₂ d₂)) =
      (compOf₁ cT dT).comp eTc.symm.toMonoidHom :=
    Coprod.hom_ext (by ext _; simp [bwd, map₁]) (by ext _; simp [bwd, map₂])
  have hb₂ : bwd.comp (Coprod.map (compOf₂ c₁ d₁) (compOf₂ c₂ d₂)) =
      (compOf₂ cT dT).comp eTd.symm.toMonoidHom :=
    Coprod.hom_ext (by ext _; simp [bwd, map₁]) (by ext _; simp [bwd, map₂])
  refine CospanHom.sound (cospanEquiv_repOfSurj_congr _ _ _ _ _ _ _ _ _ _
    ((MonoidHom.toMulEquiv fwd bwd (compPushout_hom_ext
      (MonoidHom.ext fun x ↦ by rw [← eTc.symm_apply_apply x]
                                simpa [fwd, eTc, cT, dT] using DFunLike.congr_fun hb₁ (eTc x))
      (MonoidHom.ext fun y ↦ by rw [← eTd.symm_apply_apply y]
                                simpa [fwd, eTd, cT, dT] using DFunLike.congr_fun hb₂ (eTd y)))
      (Coprod.hom_ext
        (compPushout_hom_ext (QuotientGroup.monoidHom_ext _ <| FreeGroup.ext_hom _ _ fun _ ↦ ?_)
          (QuotientGroup.monoidHom_ext _ <| FreeGroup.ext_hom _ _ fun _ ↦ ?_))
        (compPushout_hom_ext (QuotientGroup.monoidHom_ext _ <| FreeGroup.ext_hom _ _ fun _ ↦ ?_)
          (QuotientGroup.monoidHom_ext _ <| FreeGroup.ext_hom _ _ fun _ ↦ ?_)))).trans
      (MulEquiv.coprodCongr (compRepPushoutIso c₁ d₁).symm (compRepPushoutIso c₂ d₂).symm))
    (freeGroupAddElim_ext (FreeGroup.ext_hom _ _ fun _ ↦ ?_) (FreeGroup.ext_hom _ _ fun _ ↦ ?_))
    (freeGroupAddElim_ext (FreeGroup.ext_hom _ _ fun _ ↦ ?_) (FreeGroup.ext_hom _ _ fun _ ↦ ?_)))
  all_goals simp [fwd, bwd, map₁, map₂, cT, dT, eTc, eTd, compRep_left, compRep_right]

end CospanTensor

/-!
Helper lemma `Papers.arxiv_1701_00567.freeGroupAddElim_ext` (`freeGroupAddElim_ext`) provides
extensionality for additive eliminators out of free groups used in the `ProdCospan` construction.
-/

end Papers.arxiv_1701_00567
