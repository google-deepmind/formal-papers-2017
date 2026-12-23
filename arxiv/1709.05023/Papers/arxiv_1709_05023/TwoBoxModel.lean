/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengwei Liu, Kim Morrison, David
   Penneys, "Lifting shadings on symmetrically self-dual subfactor planar algebras",
   arXiv:1709.05023 (v1), https://arxiv.org/abs/1709.05023. Original paper copyright (c) 2017
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
module

public import Papers.arxiv_1709_05023.GroupSubfactor

/-!
# A model of the hypotheses of Theorems 3.1 and 3.2

`GroupSubfactor.lean` proves Theorems 3.1 and 3.2 of Liu, Morrison and Penneys, *Lifting shadings
on symmetrically self-dual subfactor planar algebras* (`arXiv:1709.05023v1`), for every
`ExchangeRelationGroupSubfactor T A`. This module shows that such structures exist, for every
finite abelian group `A`, so that those theorems are not vacuous.

The model is deliberately small. It is not the group subfactor planar algebra `P^A_•`, only its
0-boxes and 2-boxes, with exactly the planar operations that the proof of Thm. 3.1 uses:

* the box spaces are `ℂ` in degree `0`, the spaces `P^A_{2,±}` of `TwoBox.lean` in degree `2`,
  and zero in all other degrees;
* a tangle is, by definition, a multilinear operation on these spaces which is intertwined by
  every 2-box `∗`-isomorphism (`TwoBoxUnshadedOp`, `TwoBoxShadedOp`); tangles compose as
  multilinear maps, and the resulting planar algebra `twoBoxPlanarStarAlgebra A` lets each tangle
  act by its own operation;
* among the tangles are the empty diagram, the string Fourier transform, the trace, the
  contragredient, the multiplication and the coproduct.

Every 2-box `∗`-isomorphism then extends to a `∗`-isomorphism from the planar algebra to its
dual, and the six tangles above force every such isomorphism to arise in this way and to be
determined by its 2-box part. This is `twoBoxGroupSubfactor A`.

## Main definitions

* `twoBoxTangleSystem A`: the planar tangle system of the model.
* `twoBoxGroupSubfactor A : ExchangeRelationGroupSubfactor (twoBoxTangleSystem A) A`.
-/

namespace Papers.arxiv_1709_05023

open CategoryTheory.Operad

public section

section TwoBoxModel

/-!
## Box spaces

The box spaces are indexed by the number of boundary points `m` and a shading: `ℂ` for `m = 0`,
`P^A_{2,±}` for `m = 4`, and the zero module otherwise.
-/

/-- The group law of `ℤ/2` on `Shading`: `unshaded` is the identity and `shaded` is the flip. -/
@[expose] def Shading.mul : Shading → Shading → Shading
  | Shading.unshaded, s => s
  | Shading.shaded, s => s.flip

lemma Shading.mul_unshaded_left (s : Shading) : Shading.mul Shading.unshaded s = s := rfl
lemma Shading.mul_shaded_left (s : Shading) : Shading.mul Shading.shaded s = s.flip := rfl
lemma Shading.mul_unshaded_right (s : Shading) : Shading.mul s Shading.unshaded = s := by
  cases s <;> rfl
lemma Shading.mul_shaded_right (s : Shading) : Shading.mul s Shading.shaded = s.flip := by
  cases s <;> rfl
lemma Shading.mul_flip_left (s t : Shading) : Shading.mul s.flip t = (Shading.mul s t).flip := by
  cases s <;> cases t <;> rfl
lemma Shading.mul_flip_right (s t : Shading) : Shading.mul s t.flip = (Shading.mul s t).flip := by
  cases s <;> cases t <;> rfl
lemma Shading.mul_assoc (s t u : Shading) :
    Shading.mul (Shading.mul s t) u = Shading.mul s (Shading.mul t u) := by
  cases s <;> cases t <;> cases u <;> rfl

/-- The box spaces of the model, indexed by the number `m` of boundary points and a shading:
`ℂ` for `m = 0`, `P^A_{2,+}` or `P^A_{2,-}` for `m = 4`, and the zero module `PUnit` otherwise. -/
@[expose] def TwoBoxUnshadedSpace (A : Type) (c : ℕ × Shading) : Type :=
  match c.fst with
  | 0 => ℂ
  | 4 =>
    match c.snd with
    | Shading.unshaded => TwoBoxPlus A
    | Shading.shaded => TwoBoxMinus A
  | _ => PUnit

/-- The shaded box space `P_{n,s}`, which has `2n` boundary points. -/
abbrev TwoBoxSpace (A : Type) (c : ℕ × Shading) : Type :=
  TwoBoxUnshadedSpace A (2 * c.fst, c.snd)

/-- The additive group structure on `TwoBoxUnshadedSpace A c`. -/
@[expose, instance_reducible] def twoBoxUnshadedAddCommGroup (A : Type) (c : ℕ × Shading) :
    AddCommGroup (TwoBoxUnshadedSpace A c) :=
  match c with
  | (0, _) => inferInstanceAs (AddCommGroup ℂ)
  | (4, Shading.unshaded) => inferInstanceAs (AddCommGroup (TwoBoxPlus A))
  | (4, Shading.shaded) => inferInstanceAs (AddCommGroup (TwoBoxMinus A))
  | (1, _) | (2, _) | (3, _) | (_ + 5, _) => inferInstanceAs (AddCommGroup PUnit)

/-- The `ℂ`-module structure on `TwoBoxUnshadedSpace A c`. -/
@[expose, instance_reducible] def twoBoxUnshadedModule (A : Type) (c : ℕ × Shading) :
    @Module ℂ (TwoBoxUnshadedSpace A c) _
      (twoBoxUnshadedAddCommGroup A c).toAddCommMonoid :=
  match c with
  | (0, _) => inferInstanceAs (Module ℂ ℂ)
  | (4, Shading.unshaded) => inferInstanceAs (Module ℂ (TwoBoxPlus A))
  | (4, Shading.shaded) => inferInstanceAs (Module ℂ (TwoBoxMinus A))
  | (1, _) | (2, _) | (3, _) | (_ + 5, _) => inferInstanceAs (Module ℂ PUnit)

attribute [local instance] twoBoxUnshadedAddCommGroup twoBoxUnshadedModule

/-- The adjoint on `TwoBoxUnshadedSpace A c`: complex conjugation on `ℂ` and the adjoint of
`P^A_{2,±}`. -/
@[expose] def twoBoxStarOp (A : Type) [CommGroup A] (c : ℕ × Shading) :
    TwoBoxUnshadedSpace A c → TwoBoxUnshadedSpace A c :=
  match c with
  | (0, _) => (star : ℂ → ℂ)
  | (4, Shading.unshaded) => (star : TwoBoxPlus A → TwoBoxPlus A)
  | (4, Shading.shaded) => (star : TwoBoxMinus A → TwoBoxMinus A)
  | (1, _) | (2, _) | (3, _) | (_ + 5, _) => fun _ : PUnit => PUnit.unit

/-- `twoBoxStarOp` is involutive on `TwoBoxUnshadedSpace A c`. -/
lemma twoBoxStarOp_involutive (A : Type) [CommGroup A] (c : ℕ × Shading)
    (x : TwoBoxUnshadedSpace A c) :
    twoBoxStarOp A c (twoBoxStarOp A c x) = x := by
  rcases c with ⟨m, s⟩
  match m, s with
  | 0, _ => exact @star_star ℂ _ x
  | 4, Shading.unshaded =>
    exact TwoBoxPlus.ext (funext fun g => star_star ((x : TwoBoxPlus A).val g))
  | 4, Shading.shaded =>
    exact TwoBoxMinus.ext (funext fun g => by
      -- the adjoint of `P^A_{2,-}` is `u ↦ conj(u_{g⁻¹})` in coordinates
      change star (star ((x : TwoBoxMinus A).val g⁻¹⁻¹)) = (x : TwoBoxMinus A).val g
      rw [inv_inv, star_star])
  | 1, _ | 2, _ | 3, _ | _ + 5, _ => exact PUnit.ext _ _

/-- `twoBoxStarOp` is additive on `TwoBoxUnshadedSpace A c`. -/
lemma twoBoxStarOp_add (A : Type) [CommGroup A] (c : ℕ × Shading)
    (x y : TwoBoxUnshadedSpace A c) :
    twoBoxStarOp A c (x + y) = twoBoxStarOp A c x + twoBoxStarOp A c y := by
  rcases c with ⟨m, s⟩
  match m, s with
  | 0, _ => exact @star_add ℂ _ _ x y
  | 4, Shading.unshaded =>
    exact TwoBoxPlus.ext (funext fun g =>
      star_add ((x : TwoBoxPlus A).val g) ((y : TwoBoxPlus A).val g))
  | 4, Shading.shaded =>
    exact TwoBoxMinus.ext (funext fun g =>
      star_add ((x : TwoBoxMinus A).val g⁻¹) ((y : TwoBoxMinus A).val g⁻¹))
  | 1, _ | 2, _ | 3, _ | _ + 5, _ => exact PUnit.ext _ _

/-- `twoBoxStarOp` is conjugate-linear on `TwoBoxUnshadedSpace A c`. -/
lemma twoBoxStarOp_smul (A : Type) [CommGroup A] (c : ℕ × Shading) (r : ℂ)
    (x : TwoBoxUnshadedSpace A c) :
    twoBoxStarOp A c (r • x) = star r • twoBoxStarOp A c x := by
  rcases c with ⟨m, s⟩
  match m, s with
  | 0, _ => exact star_mul' r (x : ℂ)
  | 4, Shading.unshaded =>
    exact TwoBoxPlus.ext (funext fun g => star_mul' r ((x : TwoBoxPlus A).val g))
  | 4, Shading.shaded =>
    exact TwoBoxMinus.ext (funext fun g => star_mul' r ((x : TwoBoxMinus A).val g⁻¹))
  | 1, _ | 2, _ | 3, _ | _ + 5, _ => exact PUnit.ext _ _

/-- The extension of a 2-box `∗`-isomorphism `Φ` to all box spaces: the identity on `ℂ`, `Φ_±` on
`P^A_{2,±}`, and the identity on the zero modules. -/
@[expose] def twoBoxExt {A : Type} [CommGroup A] [Fintype A] [DecidableEq A]
    (Φ : GroupSubfactorTwoBoxIso A) (m : ℕ) (s : Shading) :
    TwoBoxUnshadedSpace A (m, s) ≃ₗ[ℂ] TwoBoxUnshadedSpace A (m, s.flip) :=
  match m, s with
  | 0, Shading.unshaded | 0, Shading.shaded => LinearEquiv.refl ℂ ℂ
  | 4, Shading.unshaded => Φ.phiPlus
  | 4, Shading.shaded => Φ.phiMinus
  | 1, Shading.unshaded | 1, Shading.shaded
  | 2, Shading.unshaded | 2, Shading.shaded
  | 3, Shading.unshaded | 3, Shading.shaded
  | _ + 5, Shading.unshaded | _ + 5, Shading.shaded => LinearEquiv.refl ℂ PUnit

/-- `twoBoxExt Φ` preserves the adjoint. -/
lemma twoBoxExt_star {A : Type} [CommGroup A] [Fintype A] [DecidableEq A]
    (Φ : GroupSubfactorTwoBoxIso A) (m : ℕ) (s : Shading) (x : TwoBoxUnshadedSpace A (m, s)) :
    twoBoxExt Φ m s (twoBoxStarOp A (m, s) x) =
      twoBoxStarOp A (m, s.flip) (twoBoxExt Φ m s x) := by
  match m, s with
  | 0, Shading.unshaded | 0, Shading.shaded => rfl
  | 4, Shading.unshaded => exact Φ.map_star_plus (x : TwoBoxPlus A)
  | 4, Shading.shaded => exact Φ.map_star_minus (x : TwoBoxMinus A)
  | 1, Shading.unshaded | 1, Shading.shaded
  | 2, Shading.unshaded | 2, Shading.shaded
  | 3, Shading.unshaded | 3, Shading.shaded
  | _ + 5, Shading.unshaded | _ + 5, Shading.shaded => exact PUnit.ext _ _

/-!
## Tangles

A tangle is recorded by its numbers of boundary points, the shading of each input disc relative
to the output disc, and its action on the box spaces for each of the two shadings, which every
2-box `∗`-isomorphism is required to intertwine. The operad laws are checked up to heterogeneous
equality, since the colours of a composite are only propositionally equal to those of its parts.
-/

/-- Transporting along `LinearEquiv.castIndex` preserves heterogeneous equality. -/
lemma castIndex_heq {α : Type*} (M : α → Type*)
    [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    {a b : α} (h : a = b) (x : M a) :
    LinearEquiv.castIndex ℂ M h x ≍ x := by
  subst h; exact HEq.rfl

/-- Applying a dependent function to equal arguments yields heterogeneously equal values. -/
lemma fun_heq_of_eq {α : Type*} {β : α → Type*} (f : ∀ a, β a) {a b : α} (h : a = b) :
    f a ≍ f b := by
  subst h; exact HEq.rfl

/-- Heterogeneous congruence for `twoBoxExt`. -/
lemma twoBoxExt_heq_congr {A : Type} [CommGroup A] [Fintype A] [DecidableEq A]
    (Φ : GroupSubfactorTwoBoxIso A) {m₁ m₂ : ℕ} {s₁ s₂ : Shading}
    (hm : m₁ = m₂) (hs : s₁ = s₂)
    (x₁ : TwoBoxUnshadedSpace A (m₁, s₁)) (x₂ : TwoBoxUnshadedSpace A (m₂, s₂))
    (hx : x₁ ≍ x₂) :
    twoBoxExt Φ m₁ s₁ x₁ ≍ twoBoxExt Φ m₂ s₂ x₂ := by
  subst hm; subst hs
  rcases eq_of_heq hx with rfl
  exact HEq.rfl

/-- An unshaded tangle of the model with input discs indexed by `I`: the numbers of boundary
points, the shading `relSign i` of each input disc relative to the output disc, and for each
shading `s` of the output disc a multilinear action `act s` on box spaces, such that every 2-box
`∗`-isomorphism `Φ` intertwines `act s` with `act s.flip`. -/
structure TwoBoxUnshadedOp (A : Type) [CommGroup A] [Fintype A] [DecidableEq A] (I : Type) :
    Type where
  /-- Number of boundary points on each input disk. -/
  inCount : I → ℕ
  /-- Number of boundary points on the output disk. -/
  outCount : ℕ
  /-- Topological parity law: total boundary points across all disks is even. -/
  even_sum : ∀ [Fintype I], Even (outCount + ∑ i : I, inCount i)
  /-- Relative shading shift between each input disk and the output disk. -/
  relSign : I → Shading
  /-- Multilinear action of the tangle for global output shading `s`. -/
  act : ∀ s : Shading,
    MultilinearMap (RingHom.id ℂ)
      (fun i : I => TwoBoxUnshadedSpace A (inCount i, Shading.mul s (relSign i)))
      (TwoBoxUnshadedSpace A (outCount, s))
  /-- Every 2-box `∗`-isomorphism `Φ` intertwines `act s` with `act s.flip`. -/
  intertwine : ∀ (Φ : GroupSubfactorTwoBoxIso A) (s : Shading)
    (x : ∀ i : I, TwoBoxUnshadedSpace A (inCount i, Shading.mul s (relSign i))),
    twoBoxExt Φ outCount s (act s x) =
      act s.flip fun i =>
        LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A)
          (congrArg (inCount i, ·) (Shading.mul_flip_left s (relSign i)).symm)
          (twoBoxExt Φ (inCount i) (Shading.mul s (relSign i)) (x i))

variable {A : Type} [CommGroup A] [Fintype A] [DecidableEq A]

/-- Extensionality for `TwoBoxUnshadedOp` using heterogeneous equality on `act`. -/
lemma TwoBoxUnshadedOp.ext {I : Type} {D₁ D₂ : TwoBoxUnshadedOp A I}
    (hin : D₁.inCount = D₂.inCount) (hout : D₁.outCount = D₂.outCount)
    (hrel : D₁.relSign = D₂.relSign)
    (hact : ∀ (s : Shading)
      (x₁ : ∀ i : I, TwoBoxUnshadedSpace A (D₁.inCount i, Shading.mul s (D₁.relSign i)))
      (x₂ : ∀ i : I, TwoBoxUnshadedSpace A (D₂.inCount i, Shading.mul s (D₂.relSign i))),
      (∀ i, x₁ i ≍ x₂ i) → D₁.act s x₁ ≍ D₂.act s x₂) :
    D₁ = D₂ := by
  cases D₁; cases D₂
  simp only at hin hout hrel
  subst hin; subst hout; subst hrel
  congr 1
  funext s
  ext x
  exact eq_of_heq (hact s x x fun _ => HEq.rfl)

/-- Heterogeneous congruence for `TwoBoxUnshadedOp.act`. -/
lemma TwoBoxUnshadedOp.act_heq_congr {I : Type} (D : TwoBoxUnshadedOp A I)
    {s₁ s₂ : Shading} (hs : s₁ = s₂)
    (x₁ : ∀ i : I, TwoBoxUnshadedSpace A (D.inCount i, Shading.mul s₁ (D.relSign i)))
    (x₂ : ∀ i : I, TwoBoxUnshadedSpace A (D.inCount i, Shading.mul s₂ (D.relSign i)))
    (hx : ∀ i, x₁ i ≍ x₂ i) :
    D.act s₁ x₁ ≍ D.act s₂ x₂ := by
  subst hs
  have hfun : x₁ = x₂ := funext fun i => eq_of_heq (hx i)
  subst hfun
  exact HEq.rfl

/-- The identity tangle with `m` boundary points. -/
private def TwoBoxUnshadedOp.unit (m : ℕ) : TwoBoxUnshadedOp A PUnit where
  inCount _ := m
  outCount := m
  even_sum := by
    intro _
    have h1 : ∑ _ : PUnit, m = m := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
    rw [h1]
    exact ⟨m, rfl⟩
  relSign _ := Shading.unshaded
  act s :=
    { toFun := fun x =>
        LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A)
          (congrArg (m, ·) (Shading.mul_unshaded_right s)) (x PUnit.unit)
      map_update_add' := fun _ u a b => by cases u; simp only [Function.update_self, map_add]
      map_update_smul' := fun _ u r a => by
        cases u; simp only [Function.update_self, map_smul, RingHom.id_apply] }
  intertwine Φ s x := by
    apply eq_of_heq
    refine (twoBoxExt_heq_congr Φ rfl (Shading.mul_unshaded_right s).symm _ (x PUnit.unit)
      (castIndex_heq _ _ _)).trans ?_
    exact (castIndex_heq _ _ _).symm.trans (castIndex_heq _ _ _).symm

private lemma reindex_update_eq {I I' : Type} [DecidableEq I] [DecidableEq I'] (e : I' ≃ I)
    (D : TwoBoxUnshadedOp A I) (s : Shading)
    (x : ∀ i' : I', TwoBoxUnshadedSpace A (D.inCount (e i'), Shading.mul s (D.relSign (e i'))))
    (i' : I') (v : TwoBoxUnshadedSpace A (D.inCount (e i'), Shading.mul s (D.relSign (e i')))) :
    (fun i : I => LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A)
      (congrArg (fun k => (D.inCount k, Shading.mul s (D.relSign k)))
        (e.apply_symm_apply i)) (Function.update x i' v (e.symm i))) =
    Function.update (fun i : I => LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A)
      (congrArg (fun k => (D.inCount k, Shading.mul s (D.relSign k)))
        (e.apply_symm_apply i)) (x (e.symm i))) (e i') v := by
  funext i
  by_cases h : i = e i'
  · rcases h with rfl
    apply eq_of_heq
    refine (castIndex_heq _ _ _).trans ?_
    refine (fun_heq_of_eq (Function.update x i' v) (e.symm_apply_apply i')).trans ?_
    simp only [Function.update_self]
    exact HEq.rfl
  · have h' : e.symm i ≠ i' := fun hc => h (by rw [← hc, e.apply_symm_apply])
    simp only [Function.update_of_ne h', Function.update_of_ne h]

/-- Relabelling the input discs of a tangle along `e : I' ≃ I`. -/
private def TwoBoxUnshadedOp.reindex {I I' : Type} (e : I' ≃ I) (D : TwoBoxUnshadedOp A I) :
    TwoBoxUnshadedOp A I' where
  inCount i' := D.inCount (e i')
  outCount := D.outCount
  even_sum := by
    intro hI'
    let _ : Fintype I := Fintype.ofEquiv I' e
    have hsum : ∑ i' : I', D.inCount (e i') = ∑ i : I, D.inCount i :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum]
    exact D.even_sum
  relSign i' := D.relSign (e i')
  act s :=
    { toFun := fun x => D.act s fun i =>
        LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A)
          (congrArg (fun k => (D.inCount k, Shading.mul s (D.relSign k)))
            (e.apply_symm_apply i)) (x (e.symm i))
      map_update_add' := fun x i' a b => by
        have : DecidableEq I := Classical.decEq I
        rw [reindex_update_eq e D s x i' (a + b), reindex_update_eq e D s x i' a,
          reindex_update_eq e D s x i' b, (D.act s).map_update_add]
      map_update_smul' := fun x i' r a => by
        have : DecidableEq I := Classical.decEq I
        rw [reindex_update_eq e D s x i' (r • a), reindex_update_eq e D s x i' a,
          (D.act s).map_update_smul] }
  intertwine Φ s x := by
    refine (D.intertwine Φ s _).trans (congrArg (D.act s.flip) (funext fun i => ?_))
    apply eq_of_heq
    refine (castIndex_heq _ _ _).trans ?_
    refine (twoBoxExt_heq_congr Φ (by rw [e.apply_symm_apply]) (by rw [e.apply_symm_apply])
      _ (x (e.symm i)) (castIndex_heq _ _ _)).trans ?_
    exact (castIndex_heq _ _ _).symm.trans (castIndex_heq _ _ _).symm

/-- The numbers of boundary points of the input discs of a composite tangle. -/
private def partialCompInCount {I J : Type} (i₀ : I) (D : TwoBoxUnshadedOp A I)
    (D' : TwoBoxUnshadedOp A J) : GraftIndex I i₀ J → ℕ
  | Sum.inl ⟨i, _⟩ => D.inCount i
  | Sum.inr j => D'.inCount j

/-- The relative shadings of the input discs of a composite tangle. -/
private def partialCompRelSign {I J : Type} (i₀ : I) (D : TwoBoxUnshadedOp A I)
    (D' : TwoBoxUnshadedOp A J) : GraftIndex I i₀ J → Shading
  | Sum.inl ⟨i, _⟩ => D.relSign i
  | Sum.inr j => Shading.mul (D.relSign i₀) (D'.relSign j)

/-- The inputs of `D` obtained from inputs of the composite `D ∘_{i₀} D'`: the output of `D'` goes
into the disc `i₀`. -/
private noncomputable def partialCompPlug {I J : Type} (i₀ : I) (D : TwoBoxUnshadedOp A I)
    (D' : TwoBoxUnshadedOp A J) (h : D'.outCount = D.inCount i₀) (s : Shading)
    (x : ∀ p : GraftIndex I i₀ J,
      TwoBoxUnshadedSpace A
        (partialCompInCount i₀ D D' p, Shading.mul s (partialCompRelSign i₀ D D' p))) :
    ∀ i : I, TwoBoxUnshadedSpace A (D.inCount i, Shading.mul s (D.relSign i)) := by
  classical
  intro i
  exact if hi : i = i₀ then
    LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A)
      (by subst hi; exact congrArg (·, Shading.mul s (D.relSign i)) h)
      (D'.act (Shading.mul s (D.relSign i₀)) fun j =>
        LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A)
          (congrArg (D'.inCount j, ·)
            (Shading.mul_assoc s (D.relSign i₀) (D'.relSign j)).symm)
          (x (Sum.inr j)))
  else
    x (Sum.inl ⟨i, hi⟩)

private lemma partialCompPlug_update_inl {I J : Type} (i₀ : I) (D : TwoBoxUnshadedOp A I)
    (D' : TwoBoxUnshadedOp A J) (h : D'.outCount = D.inCount i₀) (s : Shading)
    (x : ∀ p : GraftIndex I i₀ J,
      TwoBoxUnshadedSpace A
        (partialCompInCount i₀ D D' p, Shading.mul s (partialCompRelSign i₀ D D' p)))
    (i : I) (hi : i ≠ i₀) (v : TwoBoxUnshadedSpace A (D.inCount i, Shading.mul s (D.relSign i)))
    [DecidableEq (GraftIndex I i₀ J)] [DecidableEq I] :
    partialCompPlug i₀ D D' h s (Function.update x (Sum.inl ⟨i, hi⟩) v) =
      Function.update (partialCompPlug i₀ D D' h s x) i v := by
  funext i'
  unfold partialCompPlug
  by_cases h1 : i' = i₀
  · rcases h1 with rfl
    have hne : i' ≠ i := hi.symm
    simp only [↓reduceDIte, Function.update_of_ne hne]
    congr 2
    funext j
    simp only [Function.update, Sum.inr_ne_inl, ↓reduceDIte]
  · by_cases h2 : i' = i
    · rcases h2 with rfl
      simp only [h1, Function.update, ↓reduceDIte]
    · have hne' : (Sum.inl ⟨i', h1⟩ : GraftIndex I i₀ J) ≠ Sum.inl ⟨i, hi⟩ :=
        fun hc => h2 (congrArg Subtype.val (Sum.inl.inj hc))
      simp only [h1, Function.update, h2, hne', ↓reduceDIte]
      rfl

private lemma partialCompPlug_update_inr {I J : Type} (i₀ : I) (D : TwoBoxUnshadedOp A I)
    (D' : TwoBoxUnshadedOp A J) (h : D'.outCount = D.inCount i₀) (s : Shading)
    (x : ∀ p : GraftIndex I i₀ J,
      TwoBoxUnshadedSpace A
        (partialCompInCount i₀ D D' p, Shading.mul s (partialCompRelSign i₀ D D' p)))
    (j : J)
    (v : TwoBoxUnshadedSpace A
      (D'.inCount j, Shading.mul s (Shading.mul (D.relSign i₀) (D'.relSign j))))
    [DecidableEq (GraftIndex I i₀ J)] [DecidableEq I] :
    partialCompPlug i₀ D D' h s (Function.update x (Sum.inr j) v) =
      Function.update (partialCompPlug i₀ D D' h s x) i₀
        (LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A)
          (congrArg (·, Shading.mul s (D.relSign i₀)) h)
          (D'.act (Shading.mul s (D.relSign i₀)) fun j' =>
            LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A)
              (congrArg (D'.inCount j', ·)
                (Shading.mul_assoc s (D.relSign i₀) (D'.relSign j')).symm)
              (Function.update x (Sum.inr j) v (Sum.inr j')))) := by
  funext i'
  unfold partialCompPlug
  by_cases h1 : i' = i₀
  · rcases h1 with rfl
    simp only [↓reduceDIte, Function.update_self]
  · simp only [h1, Function.update, Sum.inl_ne_inr, ↓reduceDIte]
    rfl

private lemma partialComp_even_sum {I J : Type} [Finite I] [Finite J]
    (i₀ : I) (D : TwoBoxUnshadedOp A I) (D' : TwoBoxUnshadedOp A J)
    (h : D'.outCount = D.inCount i₀) [hP : Fintype (GraftIndex I i₀ J)] :
    Even (D.outCount + ∑ p : GraftIndex I i₀ J, partialCompInCount i₀ D D' p) := by
  classical
  have : Fintype I := Fintype.ofFinite I
  have : Fintype J := Fintype.ofFinite J
  have hD : Even (D.outCount + ∑ i : I, D.inCount i) := D.even_sum
  have hD' : Even (D'.outCount + ∑ j : J, D'.inCount j) := D'.even_sum
  have hsumP : ∑ p : GraftIndex I i₀ J, partialCompInCount i₀ D D' p =
      (∑ i : { i : I // i ≠ i₀ }, D.inCount i.val) + ∑ j : J, D'.inCount j := by
    have heq : hP = @instFintypeSum _ _ _ _ := Subsingleton.elim _ _
    subst heq
    rw [Fintype.sum_sum_type]
    rfl
  have hsplit : ∑ i : I, D.inCount i =
      D.inCount i₀ + ∑ i : { i : I // i ≠ i₀ }, D.inCount i.val :=
    Fintype.sum_eq_add_sum_subtype_ne D.inCount i₀
  have htot : Even ((D.outCount + ∑ i : I, D.inCount i) +
      (D'.outCount + ∑ j : J, D'.inCount j)) := hD.add hD'
  have harith : (D.outCount + ∑ i : I, D.inCount i) +
      (D'.outCount + ∑ j : J, D'.inCount j) =
      (D.outCount + ∑ p : GraftIndex I i₀ J, partialCompInCount i₀ D D' p) +
        2 * D.inCount i₀ := by
    rw [hsumP, hsplit, h]
    omega
  rw [harith, Nat.even_add] at htot
  exact htot.mpr ⟨D.inCount i₀, by omega⟩

private lemma partialComp_inner_update {I J : Type} [DecidableEq J]
    (i₀ : I) (D : TwoBoxUnshadedOp A I) (D' : TwoBoxUnshadedOp A J) (s : Shading)
    (x : ∀ p : GraftIndex I i₀ J,
      TwoBoxUnshadedSpace A
        (partialCompInCount i₀ D D' p, Shading.mul s (partialCompRelSign i₀ D D' p)))
    (j : J)
    (v : TwoBoxUnshadedSpace A
      (D'.inCount j, Shading.mul s (Shading.mul (D.relSign i₀) (D'.relSign j))))
    [DecidableEq (GraftIndex I i₀ J)] :
    (fun j' : J => LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A)
      (congrArg (D'.inCount j', ·)
        (Shading.mul_assoc s (D.relSign i₀) (D'.relSign j')).symm)
      (Function.update x (Sum.inr j) v (Sum.inr j'))) =
    Function.update (fun j' : J => LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A)
      (congrArg (D'.inCount j', ·)
        (Shading.mul_assoc s (D.relSign i₀) (D'.relSign j')).symm)
      (x (Sum.inr j'))) j
      (LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A)
        (congrArg (D'.inCount j, ·)
          (Shading.mul_assoc s (D.relSign i₀) (D'.relSign j)).symm) v) := by
  funext j'
  by_cases hj : j' = j
  · subst hj
    simp only [Function.update, ↓reduceDIte]
  · have hne : (Sum.inr j' : GraftIndex I i₀ J) ≠ Sum.inr j := fun hc => hj (Sum.inr.inj hc)
    simp only [Function.update, hne, hj, ↓reduceDIte]

/-- The composite `D ∘_{i₀} D'`, inserting `D'` into the input disc `i₀` of `D`. -/
private noncomputable def TwoBoxUnshadedOp.partialComp {I J : Type} [Finite I] [Finite J]
    (i₀ : I) (D : TwoBoxUnshadedOp A I) (D' : TwoBoxUnshadedOp A J)
    (h : D'.outCount = D.inCount i₀) :
    TwoBoxUnshadedOp A (GraftIndex I i₀ J) where
  inCount := partialCompInCount i₀ D D'
  outCount := D.outCount
  even_sum := @partialComp_even_sum A _ _ _ I J _ _ i₀ D D' h
  relSign := partialCompRelSign i₀ D D'
  act s :=
    { toFun := fun x => D.act s (partialCompPlug i₀ D D' h s x)
      map_update_add' := fun x p a b => by
        have : DecidableEq I := Classical.decEq I
        have : DecidableEq J := Classical.decEq J
        rcases p with ⟨i, hi⟩ | j
        · rw [partialCompPlug_update_inl i₀ D D' h s x i hi (a + b),
            partialCompPlug_update_inl i₀ D D' h s x i hi a,
            partialCompPlug_update_inl i₀ D D' h s x i hi b]
          exact (D.act s).map_update_add (partialCompPlug i₀ D D' h s x) i a b
        · rw [partialCompPlug_update_inr i₀ D D' h s x j (a + b),
            partialCompPlug_update_inr i₀ D D' h s x j a,
            partialCompPlug_update_inr i₀ D D' h s x j b,
            partialComp_inner_update i₀ D D' s x j (a + b),
            partialComp_inner_update i₀ D D' s x j a,
            partialComp_inner_update i₀ D D' s x j b]
          have hadd :
              LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A)
                  (congrArg (D'.inCount j, ·)
                    (Shading.mul_assoc s (D.relSign i₀) (D'.relSign j)).symm) (a + b) =
                LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A)
                  (congrArg (D'.inCount j, ·)
                    (Shading.mul_assoc s (D.relSign i₀) (D'.relSign j)).symm) a +
                LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A)
                  (congrArg (D'.inCount j, ·)
                    (Shading.mul_assoc s (D.relSign i₀) (D'.relSign j)).symm) b :=
            map_add (LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A) _) a b
          rw [hadd, (D'.act _).map_update_add, map_add, (D.act s).map_update_add]
      map_update_smul' := fun x p r a => by
        have : DecidableEq I := Classical.decEq I
        have : DecidableEq J := Classical.decEq J
        rcases p with ⟨i, hi⟩ | j
        · rw [partialCompPlug_update_inl i₀ D D' h s x i hi (r • a),
            partialCompPlug_update_inl i₀ D D' h s x i hi a]
          exact (D.act s).map_update_smul (partialCompPlug i₀ D D' h s x) i r a
        · rw [partialCompPlug_update_inr i₀ D D' h s x j (r • a),
            partialCompPlug_update_inr i₀ D D' h s x j a,
            partialComp_inner_update i₀ D D' s x j (r • a),
            partialComp_inner_update i₀ D D' s x j a]
          have hsmul :
              LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A)
                  (congrArg (D'.inCount j, ·)
                    (Shading.mul_assoc s (D.relSign i₀) (D'.relSign j)).symm) (r • a) =
                r • LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A)
                  (congrArg (D'.inCount j, ·)
                    (Shading.mul_assoc s (D.relSign i₀) (D'.relSign j)).symm) a :=
            map_smul (LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A) _) r a
          rw [hsmul, (D'.act _).map_update_smul, map_smul, (D.act s).map_update_smul]
          rfl }
  intertwine Φ s x := by
    classical
    refine (D.intertwine Φ s _).trans (congrArg (D.act s.flip) (funext fun i => ?_))
    unfold partialCompPlug
    by_cases hi : i = i₀
    · rcases hi with rfl
      simp only [↓reduceDIte]
      apply eq_of_heq
      refine (castIndex_heq _ _ _).trans ?_
      refine (twoBoxExt_heq_congr Φ h.symm rfl _ _ (castIndex_heq _ _ _)).trans ?_
      rw [D'.intertwine Φ (Shading.mul s (D.relSign i))]
      refine (D'.act_heq_congr (Shading.mul_flip_left s (D.relSign i)).symm _ _ fun j => ?_).trans
        (castIndex_heq _ _ _).symm
      refine (castIndex_heq _ _ _).trans ?_
      refine (twoBoxExt_heq_congr Φ rfl (Shading.mul_assoc s (D.relSign i) (D'.relSign j))
        _ (x (Sum.inr j)) (castIndex_heq _ _ _)).trans ?_
      exact (castIndex_heq _ _ _).symm.trans (castIndex_heq _ _ _).symm
    · simp only [hi, ↓reduceDIte]
      rfl

private lemma twoBoxUnshaded_partialComp_assoc {I J K : Type} [Finite I] [Finite J] [Finite K]
    (D : TwoBoxUnshadedOp A I) (i₀ : I) (D' : TwoBoxUnshadedOp A J) (j₀ : J)
    (D'' : TwoBoxUnshadedOp A K) (h₁ : D'.outCount = D.inCount i₀)
    (h₂ : D''.outCount = D'.inCount j₀) :
    TwoBoxUnshadedOp.partialComp (Sum.inr j₀) (TwoBoxUnshadedOp.partialComp i₀ D D' h₁) D'' h₂ =
      TwoBoxUnshadedOp.reindex (graftAssocEquiv I i₀ J j₀ K)
        (TwoBoxUnshadedOp.partialComp i₀ D (TwoBoxUnshadedOp.partialComp j₀ D' D'' h₂) h₁) := by
  classical
  refine TwoBoxUnshadedOp.ext
    (funext fun p => by rcases p with ⟨⟨i, _⟩ | j, _⟩ | k <;> rfl) rfl
    (funext fun p => by
      rcases p with ⟨⟨i, _⟩ | j, _⟩ | k
      · rfl
      · rfl
      · exact Shading.mul_assoc (D.relSign i₀) (D'.relSign j₀) (D''.relSign k))
    fun s x₁ x₂ hx => ?_
  refine D.act_heq_congr rfl _ _ fun i => ?_
  unfold partialCompPlug
  by_cases hi : i = i₀
  · rcases hi with rfl
    simp only [↓reduceDIte]
    refine (castIndex_heq _ _ _).trans ?_
    refine (D'.act_heq_congr rfl _ _ fun j => ?_).trans (castIndex_heq _ _ _).symm
    unfold partialCompPlug
    by_cases hj : j = j₀
    · rcases hj with rfl
      simp only [↓reduceDIte]
      refine (castIndex_heq _ _ _).trans ((castIndex_heq _ _ _).trans ?_)
      refine (D''.act_heq_congr (Shading.mul_assoc s (D.relSign i) (D'.relSign j)).symm _ _
        fun k => ?_).trans (castIndex_heq _ _ _).symm
      refine (castIndex_heq _ _ _).trans ?_
      have hsymm : (graftAssocEquiv I i J j K).symm (Sum.inr (Sum.inr k)) = Sum.inr k := rfl
      exact (hx (Sum.inr k)).trans ((fun_heq_of_eq x₂ hsymm.symm).trans
        ((castIndex_heq _ _ _).symm.trans
          ((castIndex_heq _ _ _).symm.trans (castIndex_heq _ _ _).symm)))
    · simp only [hj, ↓reduceDIte]
      refine (castIndex_heq _ _ _).trans ?_
      have hne : (Sum.inr j : GraftIndex I i J) ≠ Sum.inr j₀ := fun hc => hj (Sum.inr.inj hc)
      simp only [hne, ↓reduceDIte]
      have hsymm : (graftAssocEquiv I i J j₀ K).symm (Sum.inr (Sum.inl ⟨j, hj⟩)) =
          Sum.inl ⟨Sum.inr j, hne⟩ := rfl
      exact (hx (Sum.inl ⟨Sum.inr j, hne⟩)).trans ((fun_heq_of_eq x₂ hsymm.symm).trans
        ((castIndex_heq _ _ _).symm.trans (castIndex_heq _ _ _).symm))
  · simp only [hi, ↓reduceDIte]
    have hne : (Sum.inl ⟨i, hi⟩ : GraftIndex I i₀ J) ≠ Sum.inr j₀ := Sum.inl_ne_inr
    simp only [hne, ↓reduceDIte]
    have hsymm : (graftAssocEquiv I i₀ J j₀ K).symm (Sum.inl ⟨i, hi⟩) =
        Sum.inl ⟨Sum.inl ⟨i, hi⟩, hne⟩ := rfl
    exact (hx (Sum.inl ⟨Sum.inl ⟨i, hi⟩, hne⟩)).trans
      ((fun_heq_of_eq x₂ hsymm.symm).trans (castIndex_heq _ _ _).symm)

private lemma twoBoxUnshaded_partialComp_comm {I J₁ J₂ : Type} [Finite I] [Finite J₁] [Finite J₂]
    (D : TwoBoxUnshadedOp A I) {i₁ i₂ : I} (hne : i₁ ≠ i₂)
    (D₁ : TwoBoxUnshadedOp A J₁) (D₂ : TwoBoxUnshadedOp A J₂)
    (h₁ : D₁.outCount = D.inCount i₁) (h₂ : D₂.outCount = D.inCount i₂) :
    TwoBoxUnshadedOp.partialComp (Sum.inl ⟨i₂, hne.symm⟩)
        (TwoBoxUnshadedOp.partialComp i₁ D D₁ h₁) D₂ (by exact h₂) =
      TwoBoxUnshadedOp.reindex (graftCommEquiv hne J₁ J₂)
        (TwoBoxUnshadedOp.partialComp (Sum.inl ⟨i₁, hne⟩)
          (TwoBoxUnshadedOp.partialComp i₂ D D₂ h₂) D₁ (by exact h₁)) := by
  classical
  refine TwoBoxUnshadedOp.ext
    (funext fun p => by
      rcases p with ⟨⟨i, hi₁⟩ | j₁, hne'⟩ | j₂ <;> rfl) rfl
    (funext fun p => by
      rcases p with ⟨⟨i, hi₁⟩ | j₁, hne'⟩ | j₂ <;> rfl) fun s x₁ x₂ hx => ?_
  refine D.act_heq_congr rfl _ _ fun i => ?_
  unfold partialCompPlug
  by_cases h1 : i = i₁
  · rcases h1 with rfl
    simp only [↓reduceDIte, hne]
    refine (castIndex_heq _ _ _).trans ?_
    refine (D₁.act_heq_congr rfl _ _ fun j₁ => ?_).trans (castIndex_heq _ _ _).symm
    refine (castIndex_heq _ _ _).trans ?_
    have hne1 : (Sum.inr j₁ : GraftIndex I i J₁) ≠ Sum.inl ⟨i₂, hne.symm⟩ := Sum.inr_ne_inl
    simp only [hne1, ↓reduceDIte]
    have hsymm : (graftCommEquiv hne J₁ J₂).symm (Sum.inr j₁) =
        Sum.inl ⟨Sum.inr j₁, hne1⟩ := by
      simp [graftCommEquiv]
    exact (hx (Sum.inl ⟨Sum.inr j₁, hne1⟩)).trans ((fun_heq_of_eq x₂ hsymm.symm).trans
      ((castIndex_heq _ _ _).symm.trans (castIndex_heq _ _ _).symm))
  · by_cases h2 : i = i₂
    · rcases h2 with rfl
      simp only [h1, ↓reduceDIte]
      refine (castIndex_heq _ _ _).trans ?_
      refine (D₂.act_heq_congr rfl _ _ fun j₂ => ?_).trans (castIndex_heq _ _ _).symm
      refine (castIndex_heq _ _ _).trans ?_
      have hne2 : (Sum.inr j₂ : GraftIndex I i J₂) ≠ Sum.inl ⟨i₁, hne⟩ := Sum.inr_ne_inl
      simp only [hne2, ↓reduceDIte]
      have hsymm : (graftCommEquiv hne J₁ J₂).symm (Sum.inl ⟨Sum.inr j₂, hne2⟩) =
          Sum.inr j₂ := by
        simp [graftCommEquiv]
      exact (hx (Sum.inr j₂)).trans ((fun_heq_of_eq x₂ hsymm.symm).trans
        ((castIndex_heq _ _ _).symm.trans (castIndex_heq _ _ _).symm))
    · simp only [h1, h2, ↓reduceDIte]
      have hne3 : (Sum.inl ⟨i, h1⟩ : GraftIndex I i₁ J₁) ≠ Sum.inl ⟨i₂, hne.symm⟩ :=
        fun hc => h2 (congrArg Subtype.val (Sum.inl.inj hc))
      have hne4 : (Sum.inl ⟨i, h2⟩ : GraftIndex I i₂ J₂) ≠ Sum.inl ⟨i₁, hne⟩ :=
        fun hc => h1 (congrArg Subtype.val (Sum.inl.inj hc))
      simp only [hne3, hne4, ↓reduceDIte]
      have hsymm : (graftCommEquiv hne J₁ J₂).symm (Sum.inl ⟨Sum.inl ⟨i, h2⟩, hne4⟩) =
          Sum.inl ⟨Sum.inl ⟨i, h1⟩, hne3⟩ := by
        simp [graftCommEquiv]
      exact (hx (Sum.inl ⟨Sum.inl ⟨i, h1⟩, hne3⟩)).trans
        ((fun_heq_of_eq x₂ hsymm.symm).trans (castIndex_heq _ _ _).symm)

/-- The operad of unshaded tangles of the model. -/
private noncomputable def twoBoxUnshadedOperad
    (A : Type) [CommGroup A] [Fintype A] [DecidableEq A] :
    ColoredOperad.{0, 0} ℕ where
  Op I _ := TwoBoxUnshadedOp A I
  inColor D := D.inCount
  outColor D := D.outCount
  unit := TwoBoxUnshadedOp.unit
  inColor_unit _ _ := rfl
  outColor_unit _ := rfl
  reindex := TwoBoxUnshadedOp.reindex
  inColor_reindex _ _ _ := rfl
  outColor_reindex _ _ := rfl
  reindex_refl D := by
    refine TwoBoxUnshadedOp.ext rfl rfl rfl fun s x₁ x₂ hx => ?_
    exact D.act_heq_congr rfl _ _ hx
  reindex_trans e₁ e₂ D := by
    refine TwoBoxUnshadedOp.ext rfl rfl rfl fun s x₁ x₂ hx => ?_
    exact D.act_heq_congr rfl _ _ fun i =>
      (castIndex_heq _ _ _).trans ((hx _).trans
        ((castIndex_heq _ _ _).symm.trans (castIndex_heq _ _ _).symm))
  partialComp := TwoBoxUnshadedOp.partialComp
  inColor_partialComp_inl _ _ _ _ _ := rfl
  inColor_partialComp_inr _ _ _ _ _ := rfl
  outColor_partialComp _ _ _ _ := rfl
  unit_partialComp D := by
    classical
    refine TwoBoxUnshadedOp.ext
      (funext fun p => by
        rcases p with ⟨u, hu⟩ | j
        · exact False.elim (hu (Subsingleton.elim u PUnit.unit))
        · rfl) rfl
      (funext fun p => by
        rcases p with ⟨u, hu⟩ | j
        · exact False.elim (hu (Subsingleton.elim u PUnit.unit))
        · exact Shading.mul_unshaded_left (D.relSign j)) fun s x₁ x₂ hx => ?_
    refine (castIndex_heq _ _ _).trans ?_
    unfold partialCompPlug
    simp only [↓reduceDIte]
    refine (castIndex_heq _ _ _).trans ?_
    refine D.act_heq_congr (Shading.mul_unshaded_right s) _ _ fun j => ?_
    refine (castIndex_heq _ _ _).trans ?_
    have hsymm : (punitGraftEquiv _).symm j = Sum.inr j := rfl
    exact (hx (Sum.inr j)).trans ((fun_heq_of_eq x₂ hsymm.symm).trans (castIndex_heq _ _ _).symm)
  partialComp_unit D i₀ := by
    classical
    refine TwoBoxUnshadedOp.ext
      (funext fun p => by rcases p with ⟨i, _⟩ | ⟨⟩ <;> rfl) rfl
      (funext fun p => by
        rcases p with ⟨i, _⟩ | ⟨⟩
        · rfl
        · exact Shading.mul_unshaded_right (D.relSign i₀)) fun s x₁ x₂ hx => ?_
    refine D.act_heq_congr rfl _ _ fun i => ?_
    unfold partialCompPlug
    by_cases hi : i = i₀
    · rcases hi with rfl
      simp only [↓reduceDIte]
      refine (castIndex_heq _ _ _).trans ((castIndex_heq _ _ _).trans ?_)
      refine (castIndex_heq _ _ _).trans ?_
      have hsymm : (graftPUnitEquiv _ i).symm i = Sum.inr PUnit.unit := by
        simp [graftPUnitEquiv]
      exact (hx (Sum.inr PUnit.unit)).trans
        ((fun_heq_of_eq x₂ hsymm.symm).trans (castIndex_heq _ _ _).symm)
    · simp only [hi, ↓reduceDIte]
      have hsymm : (graftPUnitEquiv _ i₀).symm i = Sum.inl ⟨i, hi⟩ := by
        simp [graftPUnitEquiv, hi]
      exact (hx (Sum.inl ⟨i, hi⟩)).trans
        ((fun_heq_of_eq x₂ hsymm.symm).trans (castIndex_heq _ _ _).symm)
  partialComp_reindex := by
    classical
    intro _ _ _ _ _ _ _ _ σ D i₀' i₀ hσ τ D' h
    rcases hσ with rfl
    refine TwoBoxUnshadedOp.ext
      (funext fun p => by rcases p with ⟨i', _⟩ | j' <;> rfl) rfl
      (funext fun p => by rcases p with ⟨i', _⟩ | j' <;> rfl) fun s x₁ x₂ hx => ?_
    refine D.act_heq_congr rfl _ _ fun i => ?_
    refine (castIndex_heq _ _ _).trans ?_
    unfold partialCompPlug
    by_cases hi : i = σ i₀'
    · rcases hi with rfl
      simp only [σ.symm_apply_apply, ↓reduceDIte]
      refine (castIndex_heq _ _ _).trans ?_
      refine (D'.act_heq_congr rfl _ _ fun j => ?_).trans (castIndex_heq _ _ _).symm
      refine (castIndex_heq _ _ _).trans ((castIndex_heq _ _ _).trans ?_)
      have hsymm : (graftReindex σ (rfl : σ i₀' = σ i₀') τ).symm (Sum.inr j) =
          Sum.inr (τ.symm j) := rfl
      exact (hx (Sum.inr (τ.symm j))).trans ((fun_heq_of_eq x₂ hsymm.symm).trans
        ((castIndex_heq _ _ _).symm.trans (castIndex_heq _ _ _).symm))
    · have hi' : σ.symm i ≠ i₀' := fun hc => hi (by rw [← hc, σ.apply_symm_apply])
      simp only [hi, hi', ↓reduceDIte]
      have hsymm : (graftReindex σ rfl τ).symm (Sum.inl ⟨i, hi⟩) =
          Sum.inl ⟨σ.symm i, hi'⟩ := by
        simp [graftReindex]
      exact (hx (Sum.inl ⟨σ.symm i, hi'⟩)).trans
        ((fun_heq_of_eq x₂ hsymm.symm).trans (castIndex_heq _ _ _).symm)
  partialComp_assoc D i₀ D' j₀ D'' h₁ h₂ :=
    twoBoxUnshaded_partialComp_assoc D i₀ D' j₀ D'' h₁ h₂
  partialComp_comm D _ _ hne D₁ D₂ h₁ h₂ :=
    twoBoxUnshaded_partialComp_comm D hne D₁ D₂ h₁ h₂

/-!
## Shaded tangles and the planar tangle system
-/

/-- A shaded tangle of the model: an unshaded tangle all of whose discs have an even number of
boundary points, together with the shading `outSign` of the output disc. -/
structure TwoBoxShadedOp (A : Type) [CommGroup A] [Fintype A] [DecidableEq A] (I : Type) :
    Type where
  /-- Half the boundary-point count on each input disk. -/
  inHalf : I → ℕ
  /-- Half the boundary-point count on the output disk. -/
  outHalf : ℕ
  /-- Distinguished-interval shading of the output disk. -/
  outSign : Shading
  /-- Underlying unshaded tangle. -/
  unshaded : TwoBoxUnshadedOp A I
  /-- Input counts equal `2 * inHalf`. -/
  inCount_eq : unshaded.inCount = fun i => 2 * inHalf i
  /-- Output count equals `2 * outHalf`. -/
  outCount_eq : unshaded.outCount = 2 * outHalf

/-- Two shaded tangles in `TwoBoxShadedOp` are equal if their underlying unshaded tangles and
output shadings agree. -/
lemma TwoBoxShadedOp.ext_of_unshaded {I : Type} {S₁ S₂ : TwoBoxShadedOp A I}
    (hun : S₁.unshaded = S₂.unshaded) (hs : S₁.outSign = S₂.outSign) : S₁ = S₂ := by
  cases S₁ with
  | mk ih₁ oh₁ os₁ u₁ hic₁ hoc₁ =>
    cases S₂ with
    | mk ih₂ oh₂ os₂ u₂ hic₂ hoc₂ =>
      simp only at hun hs
      subst hun; subst hs
      have hih : ih₁ = ih₂ := funext fun i => by
        have h := congrFun (hic₁.symm.trans hic₂) i
        omega
      have hoh : oh₁ = oh₂ := by
        have h := hoc₁.symm.trans hoc₂
        omega
      subst hih; subst hoh
      rfl

/-- The operad of shaded tangles of the model. -/
private noncomputable def twoBoxShadedOperad
    (A : Type) [CommGroup A] [Fintype A] [DecidableEq A] :
    ColoredOperad.{0, 0} (ℕ × Shading) where
  Op I _ := TwoBoxShadedOp A I
  inColor S i := (S.inHalf i, Shading.mul S.outSign (S.unshaded.relSign i))
  outColor S := (S.outHalf, S.outSign)
  unit c :=
    { inHalf := fun _ => c.fst
      outHalf := c.fst
      outSign := c.snd
      unshaded := (twoBoxUnshadedOperad A).unit (2 * c.fst)
      inCount_eq := rfl
      outCount_eq := rfl }
  inColor_unit c _ := Prod.ext rfl (Shading.mul_unshaded_right c.snd)
  outColor_unit _ := rfl
  reindex e S :=
    { inHalf := fun i' => S.inHalf (e i')
      outHalf := S.outHalf
      outSign := S.outSign
      unshaded := (twoBoxUnshadedOperad A).reindex e S.unshaded
      inCount_eq := funext fun i' => congrFun S.inCount_eq (e i')
      outCount_eq := S.outCount_eq }
  inColor_reindex _ _ _ := rfl
  outColor_reindex _ _ := rfl
  reindex_refl S := TwoBoxShadedOp.ext_of_unshaded ((twoBoxUnshadedOperad A).reindex_refl _) rfl
  reindex_trans e₁ e₂ S :=
    TwoBoxShadedOp.ext_of_unshaded ((twoBoxUnshadedOperad A).reindex_trans e₁ e₂ _) rfl
  partialComp i₀ S S' h :=
    { inHalf := fun p => match p with
        | Sum.inl ⟨i, _⟩ => S.inHalf i
        | Sum.inr j => S'.inHalf j
      outHalf := S.outHalf
      outSign := S.outSign
      unshaded := (twoBoxUnshadedOperad A).partialComp i₀ S.unshaded S'.unshaded
        (by
          have hfst : S'.outHalf = S.inHalf i₀ := congrArg Prod.fst h
          have h1 : (twoBoxUnshadedOperad A).outColor S'.unshaded = 2 * S'.outHalf :=
            S'.outCount_eq
          have h2 : (twoBoxUnshadedOperad A).inColor S.unshaded i₀ = 2 * S.inHalf i₀ :=
            congrFun S.inCount_eq i₀
          rw [h1, h2, hfst])
      inCount_eq := funext fun p => by
        rcases p with ⟨i, _⟩ | j
        · exact congrFun S.inCount_eq i
        · exact congrFun S'.inCount_eq j
      outCount_eq := S.outCount_eq }
  inColor_partialComp_inl _ _ _ _ _ := rfl
  inColor_partialComp_inr i₀ S S' h j := by
    have hsnd : S'.outSign = Shading.mul S.outSign (S.unshaded.relSign i₀) := congrArg Prod.snd h
    exact Prod.ext rfl (by
      dsimp only [twoBoxUnshadedOperad, TwoBoxUnshadedOp.partialComp, partialCompRelSign]
      rw [← Shading.mul_assoc, ← hsnd])
  outColor_partialComp _ _ _ _ := rfl
  unit_partialComp S := by
    refine TwoBoxShadedOp.ext_of_unshaded ?_ rfl
    have hc : (twoBoxUnshadedOperad A).unit (2 * S.outHalf) =
        (twoBoxUnshadedOperad A).unit ((twoBoxUnshadedOperad A).outColor S.unshaded) :=
      congrArg (twoBoxUnshadedOperad A).unit S.outCount_eq.symm
    exact (ColoredOperad.partialComp_congr (twoBoxUnshadedOperad A) PUnit.unit hc rfl _ _).trans
      ((twoBoxUnshadedOperad A).unit_partialComp S.unshaded)
  partialComp_unit S i₀ := by
    refine TwoBoxShadedOp.ext_of_unshaded ?_ rfl
    have hc : (twoBoxUnshadedOperad A).unit (2 * S.inHalf i₀) =
        (twoBoxUnshadedOperad A).unit ((twoBoxUnshadedOperad A).inColor S.unshaded i₀) :=
      congrArg (twoBoxUnshadedOperad A).unit (congrFun S.inCount_eq i₀).symm
    exact (ColoredOperad.partialComp_congr (twoBoxUnshadedOperad A) i₀ rfl hc _ _).trans
      ((twoBoxUnshadedOperad A).partialComp_unit S.unshaded i₀)
  partialComp_reindex := by
    intro _ _ _ _ _ _ _ _ σ S _ _ hσ τ S' _
    exact TwoBoxShadedOp.ext_of_unshaded
      ((twoBoxUnshadedOperad A).partialComp_reindex σ S.unshaded hσ τ S'.unshaded _) rfl
  partialComp_assoc S i₀ S' j₀ S'' h₁ h₂ :=
    TwoBoxShadedOp.ext_of_unshaded
      ((twoBoxUnshadedOperad A).partialComp_assoc _ i₀ _ j₀ _ _ _) rfl
  partialComp_comm := by
    intro _ _ _ _ _ _ S _ _ hne S₁ S₂ _ _
    exact TwoBoxShadedOp.ext_of_unshaded
      ((twoBoxUnshadedOperad A).partialComp_comm S.unshaded hne S₁.unshaded S₂.unshaded _ _) rfl

/-- The planar tangle system of the model for a finite abelian group `A`. -/
noncomputable def twoBoxTangleSystem
    (A : Type) [CommGroup A] [Fintype A] [DecidableEq A] :
    PlanarTangleSystem.{0} where
  unshaded := twoBoxUnshadedOperad A
  even_sum U := U.even_sum
  shaded := twoBoxShadedOperad A
  op S := { S with outSign := S.outSign.flip }
  inColor_op S i := Prod.ext rfl (Shading.mul_flip_left S.outSign (S.unshaded.relSign i))
  outColor_op _ := rfl
  op_op S := TwoBoxShadedOp.ext_of_unshaded rfl (Shading.flip_flip S.outSign)
  op_unit _ := TwoBoxShadedOp.ext_of_unshaded rfl rfl
  op_reindex _ _ := TwoBoxShadedOp.ext_of_unshaded rfl rfl
  op_partialComp _ _ _ _ := TwoBoxShadedOp.ext_of_unshaded rfl rfl
  forget S := S.unshaded
  inColor_forget S i := congrFun S.inCount_eq i
  outColor_forget S := S.outCount_eq
  forget_op _ := rfl
  forget_unit _ := rfl
  forget_reindex _ _ := rfl
  forget_partialComp _ _ _ _ := rfl
  sh U hU :=
    { inHalf := fun i => U.inCount i / 2
      outHalf := U.outCount / 2
      outSign := Shading.unshaded
      unshaded := U
      inCount_eq := funext fun i => (Nat.mul_div_cancel' (even_iff_two_dvd.mp (hU.right i))).symm
      outCount_eq := (Nat.mul_div_cancel' (even_iff_two_dvd.mp hU.left)).symm }
  forget_sh _ _ := rfl
  outSign_sh _ _ := rfl
  shaded_ext_of_forget h1 h2 := TwoBoxShadedOp.ext_of_unshaded h1 h2

/-!
## The planar `∗`-algebra
-/

private lemma twoBoxZ_update_arg {I : Type} (S : TwoBoxShadedOp A I) [DecidableEq I]
    (x : ∀ i : I, TwoBoxSpace A (S.inHalf i, Shading.mul S.outSign (S.unshaded.relSign i)))
    (i : I) (v : TwoBoxSpace A (S.inHalf i, Shading.mul S.outSign (S.unshaded.relSign i))) :
    (fun i' => LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A)
      (congrArg (·, Shading.mul S.outSign (S.unshaded.relSign i'))
        (congrFun S.inCount_eq i').symm) (Function.update x i v i')) =
    Function.update (fun i' => LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A)
      (congrArg (·, Shading.mul S.outSign (S.unshaded.relSign i'))
        (congrFun S.inCount_eq i').symm) (x i')) i
      (LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A)
        (congrArg (·, Shading.mul S.outSign (S.unshaded.relSign i))
          (congrFun S.inCount_eq i).symm) v) := by
  funext i'; by_cases h : i' = i
  · subst h; simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

/-- The action of a shaded tangle on the shaded box spaces. -/
private noncomputable def twoBoxZ {I : Type} (S : TwoBoxShadedOp A I) :
    MultilinearMap (RingHom.id ℂ)
      (fun i : I => TwoBoxSpace A (S.inHalf i, Shading.mul S.outSign (S.unshaded.relSign i)))
      (TwoBoxSpace A (S.outHalf, S.outSign)) where
  toFun x :=
    LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A) (congrArg (·, S.outSign) S.outCount_eq)
      (S.unshaded.act S.outSign fun i =>
        LinearEquiv.castIndex ℂ (TwoBoxUnshadedSpace A)
          (congrArg (·, Shading.mul S.outSign (S.unshaded.relSign i))
            (congrFun S.inCount_eq i).symm) (x i))
  map_update_add' x i a b := by
    rw [twoBoxZ_update_arg, twoBoxZ_update_arg, twoBoxZ_update_arg, map_add,
      (S.unshaded.act S.outSign).map_update_add, map_add]
  map_update_smul' x i r a := by
    rw [twoBoxZ_update_arg, twoBoxZ_update_arg, map_smul,
      (S.unshaded.act S.outSign).map_update_smul, map_smul]

/-- The shaded planar `∗`-algebra of the model: every tangle acts by its own action. -/
private noncomputable def twoBoxPlanarStarAlgebra
    (A : Type) [CommGroup A] [Fintype A] [DecidableEq A] :
    ShadedPlanarStarAlgebra.{0, 0, 0} ℂ (twoBoxTangleSystem A) where
  Space := TwoBoxSpace A
  instAddCommGroup c := twoBoxUnshadedAddCommGroup A (2 * c.fst, c.snd)
  instModule c := twoBoxUnshadedModule A (2 * c.fst, c.snd)
  Z S := twoBoxZ S
  Z_unit c x := by
    apply eq_of_heq
    refine (castIndex_heq (TwoBoxSpace A) _ _).trans ?_
    refine (castIndex_heq (TwoBoxUnshadedSpace A) _ _).trans ?_
    refine (castIndex_heq (TwoBoxUnshadedSpace A) _ _).trans ?_
    exact (castIndex_heq (TwoBoxUnshadedSpace A) _ _).trans
      (castIndex_heq (TwoBoxSpace A) _ _).symm
  Z_reindex e S x := by
    apply eq_of_heq
    refine (castIndex_heq (TwoBoxSpace A) _ _).trans ?_
    refine (castIndex_heq (TwoBoxUnshadedSpace A) _ _).trans ?_
    refine (S.unshaded.act_heq_congr rfl _ _ fun i => ?_).trans
      (castIndex_heq (TwoBoxUnshadedSpace A) _ _).symm
    refine (castIndex_heq (TwoBoxUnshadedSpace A) _ _).trans
      ((castIndex_heq (TwoBoxUnshadedSpace A) _ _).trans ?_)
    refine HEq.trans ?_ (castIndex_heq (TwoBoxUnshadedSpace A) _ _).symm
    exact (castIndex_heq (TwoBoxSpace A) _ _).symm
  Z_partialComp i₀ S S' h x := by
    classical
    apply eq_of_heq
    refine (castIndex_heq (TwoBoxSpace A) _ _).trans ?_
    refine (castIndex_heq (TwoBoxUnshadedSpace A) _ _).trans ?_
    refine (S.unshaded.act_heq_congr rfl _ _ fun i => ?_).trans
      (castIndex_heq (TwoBoxUnshadedSpace A) _ _).symm
    unfold partialCompPlug
    by_cases hi : i = i₀
    · rcases hi with rfl
      simp only [↓reduceDIte]
      have hsnd : S'.outSign = Shading.mul S.outSign (S.unshaded.relSign i) :=
        congrArg Prod.snd h
      refine (castIndex_heq (TwoBoxUnshadedSpace A) _ _).trans ?_
      refine HEq.trans ?_ (castIndex_heq (TwoBoxUnshadedSpace A) _ _).symm
      refine HEq.trans ?_ (castIndex_heq (TwoBoxSpace A) _ _).symm
      refine HEq.trans ?_ (castIndex_heq (TwoBoxUnshadedSpace A) _ _).symm
      refine S'.unshaded.act_heq_congr hsnd.symm _ _ fun j => ?_
      refine (castIndex_heq (TwoBoxUnshadedSpace A) _ _).trans
        ((castIndex_heq (TwoBoxUnshadedSpace A) _ _).trans ?_)
      refine HEq.trans ?_ (castIndex_heq (TwoBoxUnshadedSpace A) _ _).symm
      exact (castIndex_heq (TwoBoxSpace A) _ _).symm
    · simp only [hi, ↓reduceDIte]
      refine (castIndex_heq (TwoBoxUnshadedSpace A) _ _).trans ?_
      refine HEq.trans ?_ (castIndex_heq (TwoBoxUnshadedSpace A) _ _).symm
      exact (castIndex_heq (TwoBoxSpace A) _ _).symm
  starOp c := twoBoxStarOp A (2 * c.fst, c.snd)
  starOp_involutive c := twoBoxStarOp_involutive A (2 * c.fst, c.snd)
  starOp_add c := twoBoxStarOp_add A (2 * c.fst, c.snd)
  starOp_smul c := twoBoxStarOp_smul A (2 * c.fst, c.snd)

/-!
## The six generating tangles

The empty diagram, the string Fourier transform, the trace, the contragredient, the
multiplication and the coproduct. A map of planar algebras commutes with all six, which is what
forces its 2-box part to be a `GroupSubfactorTwoBoxIso`.
-/

private def emptyMultilinear {F : Empty → Type*} [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)]
    {N : Type*} [AddCommGroup N] [Module ℂ N] (v : N) :
    MultilinearMap (RingHom.id ℂ) F N where
  toFun _ := v
  map_update_add' _ i := Empty.elim i
  map_update_smul' _ i := Empty.elim i

private def punitMultilinear {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (f : M →ₗ[ℂ] N) :
    MultilinearMap (RingHom.id ℂ) (fun _ : PUnit => M) N where
  toFun x := f (x PUnit.unit)
  map_update_add' _ u a b := by cases u; simp only [Function.update_self, map_add]
  map_update_smul' _ u r a := by
    cases u; simp only [Function.update_self, map_smul, RingHom.id_apply]

private def boolMultilinear {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (f : M → M → N)
    (haddL : ∀ a b c, f (a + b) c = f a c + f b c)
    (haddR : ∀ a b c, f a (b + c) = f a b + f a c)
    (hsmulL : ∀ (r : ℂ) a c, f (r • a) c = r • f a c)
    (hsmulR : ∀ (r : ℂ) a c, f a (r • c) = r • f a c) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Bool => M) N where
  toFun x := f (x false) (x true)
  map_update_add' x b u v := by
    cases b
    · simpa only [Function.update_self, Function.update_of_ne Bool.false_ne_true.symm] using
        haddL u v (x true)
    · simpa only [Function.update_self, Function.update_of_ne Bool.false_ne_true] using
        haddR (x false) u v
  map_update_smul' x b r u := by
    cases b
    · simpa only [Function.update_self, Function.update_of_ne Bool.false_ne_true.symm,
        RingHom.id_apply] using hsmulL r u (x true)
    · simpa only [Function.update_self, Function.update_of_ne Bool.false_ne_true,
        RingHom.id_apply] using hsmulR r (x false) u

/-- The empty diagram, which evaluates to `1 ∈ ℂ = P_{0,±}`. -/
private def emptyTangle (A : Type) [CommGroup A] [Fintype A] [DecidableEq A] :
    TwoBoxShadedOp A Empty where
  inHalf := Empty.elim
  outHalf := 0
  outSign := Shading.unshaded
  unshaded :=
    { inCount := Empty.elim
      outCount := 0
      even_sum := by intro _; exact ⟨0, by simp⟩
      relSign := Empty.elim
      act := fun s => match s with
        | Shading.unshaded => emptyMultilinear (1 : ℂ)
        | Shading.shaded => emptyMultilinear (1 : ℂ)
      intertwine := fun _ s _ => by cases s <;> rfl }
  inCount_eq := funext fun i => Empty.elim i
  outCount_eq := rfl

/-- The one-click rotation of 2-boxes, acting by the string Fourier transform. -/
private def fourierTangle (A : Type) [CommGroup A] [Fintype A] [DecidableEq A] :
    TwoBoxShadedOp A PUnit where
  inHalf _ := 2
  outHalf := 2
  outSign := Shading.shaded
  unshaded :=
    { inCount := fun _ => 4, outCount := 4
      even_sum := by
        intro _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]; exact ⟨4, rfl⟩
      relSign := fun _ => Shading.shaded
      act := fun s => match s with
        | Shading.unshaded => punitMultilinear stringFourierMinus.toLinearMap
        | Shading.shaded => punitMultilinear stringFourierPlus.toLinearMap
      intertwine := fun Φ s x => by
        cases s
        · exact Φ.phiPlus_stringFourierMinus (x PUnit.unit)
        · have hx' := congrArg stringFourierMinus (Φ.phiPlus_eq (x PUnit.unit))
          rw [LinearEquiv.apply_symm_apply] at hx'
          exact hx'.symm }
  inCount_eq := rfl
  outCount_eq := rfl

/-- The trace tangle, from 2-boxes to 0-boxes. -/
private noncomputable def traceTangle (A : Type) [CommGroup A] [Fintype A] [DecidableEq A] :
    TwoBoxShadedOp A PUnit where
  inHalf _ := 2
  outHalf := 0
  outSign := Shading.shaded
  unshaded :=
    { inCount := fun _ => 4, outCount := 0
      even_sum := by
        intro _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]; exact ⟨2, rfl⟩
      relSign := fun _ => Shading.unshaded
      act := fun s => match s with
        | Shading.unshaded => punitMultilinear TwoBoxPlus.trace
        | Shading.shaded => punitMultilinear TwoBoxMinus.trace
      intertwine := fun Φ s x => by
        cases s
        · exact (Φ.map_trace_plus (x PUnit.unit)).symm
        · exact (Φ.map_trace_minus (x PUnit.unit)).symm }
  inCount_eq := rfl
  outCount_eq := rfl

/-- The rotation of 2-boxes by `π`, acting by the contragredient. -/
private def contragredientTangle (A : Type) [CommGroup A] [Fintype A] [DecidableEq A] :
    TwoBoxShadedOp A PUnit where
  inHalf _ := 2
  outHalf := 2
  outSign := Shading.shaded
  unshaded :=
    { inCount := fun _ => 4, outCount := 4
      even_sum := by
        intro _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]; exact ⟨4, rfl⟩
      relSign := fun _ => Shading.unshaded
      act := fun s => match s with
        | Shading.unshaded => punitMultilinear TwoBoxPlus.contragredient.toLinearMap
        | Shading.shaded => punitMultilinear TwoBoxMinus.contragredient.toLinearMap
      intertwine := fun Φ s x => by
        cases s
        · exact Φ.map_contragredient_plus (x PUnit.unit)
        · exact Φ.map_contragredient_minus (x PUnit.unit) }
  inCount_eq := rfl
  outCount_eq := rfl

private lemma even_sum_bool_four (hB : Fintype Bool) :
    @Even ℕ _ (4 + @Finset.sum Bool ℕ _ (@Finset.univ Bool hB) (fun _ => 4)) := by
  have heq : hB = Bool.fintype := Subsingleton.elim _ _
  subst heq
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool]
  exact ⟨6, rfl⟩

/-- The multiplication tangle on 2-boxes. -/
private noncomputable def mulTangle (A : Type) [CommGroup A] [Fintype A] [DecidableEq A] :
    TwoBoxShadedOp A Bool where
  inHalf _ := 2
  outHalf := 2
  outSign := Shading.shaded
  unshaded :=
    { inCount := fun _ => 4, outCount := 4
      even_sum := fun {hB} => even_sum_bool_four hB
      relSign := fun _ => Shading.unshaded
      act := fun s => match s with
        | Shading.unshaded =>
          boolMultilinear (M := TwoBoxPlus A) (N := TwoBoxPlus A) (· * ·)
            (fun _ _ _ => by ext g; simp [add_mul]) (fun _ _ _ => by ext g; simp [mul_add])
            (fun _ _ _ => by ext g; simp [mul_assoc])
            (fun _ _ _ => by ext g; simp only [TwoBoxPlus.mul_val, TwoBoxPlus.smul_val]; ring)
        | Shading.shaded =>
          boolMultilinear (M := TwoBoxMinus A) (N := TwoBoxMinus A) (· * ·)
            (fun _ _ _ => by
              ext g; simp only [TwoBoxMinus.mul_val, TwoBoxMinus.add_val, add_mul,
                Finset.sum_add_distrib, mul_add])
            (fun _ _ _ => by
              ext g; simp only [TwoBoxMinus.mul_val, TwoBoxMinus.add_val, mul_add,
                Finset.sum_add_distrib])
            (fun _ _ _ => by
              ext g; simp only [TwoBoxMinus.mul_val, TwoBoxMinus.smul_val, mul_assoc,
                ← Finset.mul_sum]; ring)
            (fun r a c => by
              ext g; simp only [TwoBoxMinus.mul_val, TwoBoxMinus.smul_val]
              have h1 : (∑ h : A, a.val h * (r * c.val (h⁻¹ * g))) =
                  r * ∑ h : A, a.val h * c.val (h⁻¹ * g) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
              rw [h1]; ring)
      intertwine := fun Φ s x => by
        cases s
        · exact Φ.map_mul_plus (x false) (x true)
        · exact Φ.map_mul_minus (x false) (x true) }
  inCount_eq := rfl
  outCount_eq := rfl

/-- The coproduct tangle on 2-boxes. -/
private noncomputable def coprodTangle (A : Type) [CommGroup A] [Fintype A] [DecidableEq A] :
    TwoBoxShadedOp A Bool where
  inHalf _ := 2
  outHalf := 2
  outSign := Shading.shaded
  unshaded :=
    { inCount := fun _ => 4, outCount := 4
      even_sum := fun {hB} => even_sum_bool_four hB
      relSign := fun _ => Shading.unshaded
      act := fun s => match s with
        | Shading.unshaded =>
          boolMultilinear (M := TwoBoxPlus A) (N := TwoBoxPlus A) TwoBoxPlus.coprod
            (fun _ _ _ => by
              ext g; simp only [TwoBoxPlus.coprod_val, TwoBoxPlus.add_val, add_mul,
                Finset.sum_add_distrib, mul_add])
            (fun _ _ _ => by
              ext g; simp only [TwoBoxPlus.coprod_val, TwoBoxPlus.add_val, mul_add,
                Finset.sum_add_distrib])
            (fun _ _ _ => by
              ext g; simp only [TwoBoxPlus.coprod_val, TwoBoxPlus.smul_val, mul_assoc,
                ← Finset.mul_sum]; ring)
            (fun r a c => by
              ext g; simp only [TwoBoxPlus.coprod_val, TwoBoxPlus.smul_val]
              have h1 : (∑ h : A, a.val h * (r * c.val (h⁻¹ * g))) =
                  r * ∑ h : A, a.val h * c.val (h⁻¹ * g) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
              rw [h1]; ring)
        | Shading.shaded =>
          boolMultilinear (M := TwoBoxMinus A) (N := TwoBoxMinus A) TwoBoxMinus.coprod
            (fun _ _ _ => by ext g; simp [add_mul]) (fun _ _ _ => by ext g; simp [mul_add])
            (fun _ _ _ => by ext g; simp [mul_assoc])
            (fun _ _ _ => by ext g; simp only [TwoBoxMinus.coprod_val, TwoBoxMinus.smul_val]; ring)
      intertwine := fun Φ s x => by
        cases s
        · exact Φ.map_coprod_plus (x false) (x true)
        · exact Φ.map_coprod_minus (x false) (x true) }
  inCount_eq := rfl
  outCount_eq := rfl

/-!
## Self-dualities are determined by, and extend from, 2-boxes
-/

/-- A `ℂ`-linear automorphism of `ℂ` fixing `1` is the identity. -/
private lemma linearEquiv_complex_eq_self (f : ℂ ≃ₗ[ℂ] ℂ) (h : f 1 = 1) (z : ℂ) : f z = z := by
  simpa [h] using f.map_smul z 1

/-- A `∗`-isomorphism `P ≅ P.dual` is the identity on 0-boxes, since it fixes the empty
diagram. -/
private lemma twoBox_selfDuality_zero_eq_id (Ψ : StarSelfDuality (twoBoxPlanarStarAlgebra A))
    (s : Shading) (z : ℂ) :
    Ψ.toLinearEquiv (0, s) z = z := by
  have h1 : Ψ.toLinearEquiv (0, s) (1 : ℂ) = (1 : ℂ) := by
    cases s
    · exact Ψ.map_Z (emptyTangle A) (fun i => i.elim)
    · exact Ψ.map_Z ((twoBoxTangleSystem A).op (emptyTangle A)) (fun i => i.elim)
  exact linearEquiv_complex_eq_self (Ψ.toLinearEquiv (0, s)) h1 z

/-- A `∗`-automorphism of `P` is the identity on 0-boxes, since it fixes the empty diagram. -/
private lemma twoBox_aut_zero_eq_id
    (α : ShadedPlanarStarAlgebra.Iso (twoBoxPlanarStarAlgebra A) (twoBoxPlanarStarAlgebra A))
    (s : Shading) (z : ℂ) :
    α.toLinearEquiv (0, s) z = z := by
  have h1 : α.toLinearEquiv (0, s) (1 : ℂ) = (1 : ℂ) := by
    cases s
    · exact α.map_Z (emptyTangle A) (fun i => i.elim)
    · exact α.map_Z ((twoBoxTangleSystem A).op (emptyTangle A)) (fun i => i.elim)
  exact linearEquiv_complex_eq_self (α.toLinearEquiv (0, s)) h1 z

/-- Every 2-box `∗`-isomorphism `Φ` extends to a `∗`-isomorphism `P ≅ P.dual` of the model,
because every tangle of the model is intertwined by `Φ`. -/
private noncomputable def twoBoxStarSelfDualityOf (Φ : GroupSubfactorTwoBoxIso A) :
    StarSelfDuality (twoBoxPlanarStarAlgebra A) where
  toLinearEquiv c := twoBoxExt Φ (2 * c.fst) c.snd
  map_Z {I} _ S x := by
    let S' : TwoBoxShadedOp A I := S
    apply eq_of_heq
    refine (twoBoxExt_heq_congr Φ S'.outCount_eq.symm rfl _ _
      (castIndex_heq (TwoBoxUnshadedSpace A) _ _)).trans ?_
    refine (heq_of_eq (S'.unshaded.intertwine Φ S'.outSign _)).trans ?_
    refine HEq.trans ?_ (castIndex_heq (twoBoxPlanarStarAlgebra A).Space _ _).symm
    refine HEq.trans ?_ (castIndex_heq (TwoBoxUnshadedSpace A) _ _).symm
    refine S'.unshaded.act_heq_congr rfl _ _ fun i => ?_
    refine (castIndex_heq (TwoBoxUnshadedSpace A) _ _).trans ?_
    refine (twoBoxExt_heq_congr Φ (congrFun S'.inCount_eq i) rfl _ (x i)
      (castIndex_heq (TwoBoxUnshadedSpace A) _ _)).trans ?_
    refine HEq.trans ?_ (castIndex_heq (TwoBoxUnshadedSpace A) _ _).symm
    dsimp only [LinearEquiv.coe_toLinearMap]
    exact (twoBoxExt_heq_congr Φ rfl rfl (x i) (x i) HEq.rfl).trans
      (@castIndex_heq _ (twoBoxPlanarStarAlgebra A).Space
        (twoBoxPlanarStarAlgebra A).instAddCommGroup (twoBoxPlanarStarAlgebra A).instModule
        _ _ ((twoBoxTangleSystem A).inColor_op S i).symm
        (twoBoxExt Φ (2 * ((twoBoxTangleSystem A).shaded.inColor S i).fst)
          ((twoBoxTangleSystem A).shaded.inColor S i).snd (x i))).symm
  map_star c x := twoBoxExt_star Φ (2 * c.fst) c.snd x

/-- The six generating tangles force the 2-box part of a `∗`-isomorphism `P ≅ P.dual` to be
compatible with the 2-box operations. -/
private lemma twoBox_restrictTwoBox_preserves (Ψ : StarSelfDuality (twoBoxPlanarStarAlgebra A)) :
    TwoBoxPreserves (LinearEquiv.refl ℂ (TwoBoxPlus A))
      (LinearEquiv.refl ℂ (TwoBoxMinus A)) Ψ := by
  refine ⟨fun x => ?_, fun u => ?_, fun u => ?_, fun u v => ?_, fun u v => ?_⟩
  · have hF : Ψ.toLinearEquiv (2, Shading.shaded) (stringFourierPlus x) =
        stringFourierMinus (Ψ.toLinearEquiv (2, Shading.unshaded) x) :=
      Ψ.map_Z (fourierTangle A) (fun _ =>
        LinearEquiv.castIndex ℂ (twoBoxPlanarStarAlgebra A).Space
          (rfl : (2, Shading.unshaded) = _) x)
    have hF' := congrArg stringFourierMinus.symm hF
    exact (LinearEquiv.symm_apply_apply stringFourierMinus
      (Ψ.toLinearEquiv (2, Shading.unshaded) x)).symm.trans hF'.symm
  · have hT := Ψ.map_Z (traceTangle A) (fun _ =>
      LinearEquiv.castIndex ℂ (twoBoxPlanarStarAlgebra A).Space (rfl : (2, Shading.shaded) = _) u)
    have h0 := twoBox_selfDuality_zero_eq_id Ψ Shading.shaded (TwoBoxMinus.trace u)
    exact hT.symm.trans h0
  · exact Ψ.map_Z (contragredientTangle A) (fun _ =>
      LinearEquiv.castIndex ℂ (twoBoxPlanarStarAlgebra A).Space (rfl : (2, Shading.shaded) = _) u)
  · exact Ψ.map_Z (mulTangle A) (fun b =>
      LinearEquiv.castIndex ℂ (twoBoxPlanarStarAlgebra A).Space
        (rfl : (2, Shading.shaded) = _) (if b then v else u))
  · exact Ψ.map_Z (coprodTangle A) (fun b =>
      LinearEquiv.castIndex ℂ (twoBoxPlanarStarAlgebra A).Space
        (rfl : (2, Shading.shaded) = _) (if b then v else u))

/-- The model satisfies the hypotheses of `ExchangeRelationGroupSubfactor`, for every finite
abelian group `A`. -/
noncomputable def twoBoxGroupSubfactor (A : Type) [CommGroup A] [Fintype A] [DecidableEq A] :
    ExchangeRelationGroupSubfactor.{0, 0} (twoBoxTangleSystem A) A where
  toStarPlanarAlgebra := twoBoxPlanarStarAlgebra A
  twoBoxPlusEquiv := LinearEquiv.refl ℂ (TwoBoxPlus A)
  twoBoxMinusEquiv := LinearEquiv.refl ℂ (TwoBoxMinus A)
  twoBoxPlusEquiv_star _ := rfl
  twoBoxMinusEquiv_star _ := rfl
  restrictTwoBox_preserves Ψ := twoBox_restrictTwoBox_preserves Ψ
  restrictTwoBox_bijective := by
    constructor
    · intro Ψ₁ Ψ₂ h
      apply ShadedPlanarStarAlgebra.Iso.ext
      rintro ⟨n, s⟩ x
      match n, s with
      | 0, s =>
        exact (twoBox_selfDuality_zero_eq_id Ψ₁ s x).trans
          (twoBox_selfDuality_zero_eq_id Ψ₂ s x).symm
      | 2, Shading.unshaded =>
        exact congrArg (fun Φ : GroupSubfactorTwoBoxIso A => Φ.phiPlus x) h
      | 2, Shading.shaded =>
        exact congrArg (fun Φ : GroupSubfactorTwoBoxIso A => Φ.phiMinus x) h
      | 1, _ | _ + 3, _ => exact PUnit.ext _ _
    · intro Φ
      refine ⟨twoBoxStarSelfDualityOf Φ, ?_⟩
      apply GroupSubfactorTwoBoxIso.ext_phiMinus
      intro u
      rfl
  aut_eq_refl_of_twoBox α hplus hminus := by
    apply ShadedPlanarStarAlgebra.Iso.ext
    rintro ⟨n, s⟩ x
    match n, s with
    | 0, s => exact twoBox_aut_zero_eq_id α s x
    | 2, Shading.unshaded => exact hplus x
    | 2, Shading.shaded => exact hminus x
    | 1, _ | _ + 3, _ => exact PUnit.ext _ _

end TwoBoxModel

end

end Papers.arxiv_1709_05023
