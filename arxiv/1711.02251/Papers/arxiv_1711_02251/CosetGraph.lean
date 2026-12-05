module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongle Jiang, "Continuous cocycle
   superrigidity for coinduced actions and relative ends", arXiv:1711.02251v3,
   https://arxiv.org/abs/1711.02251. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.SchreierGraph
public import Mathlib.Data.Nat.Dist
public import Papers.arxiv_1711_02251.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Geometry of the Conner--Mihalik Coset Graph

Formalizes Section 3 (L188--L246) of Yongle Jiang's *Continuous cocycle superrigidity for
coinduced actions and relative ends* (`arXiv:1711.02251v3`):

1. **Conner--Mihalik coset graph $\Lambda(S, K, G)$** (`connerMihalikGraph`, `cosetNorm`,
   `cosetBall`, `cosetNbhd`, `connerMihalikGraph_smulIso`): adjacency characterizations, word norm,
   metric balls and $L$-neighborhoods, and left $G$-action graph automorphisms.
2. **Proposition 3.1 (1)** (`connerMihalikGraph_locallyFinite`, `connerMihalikGraph_connected`):
   local finiteness from commensurability and finiteness of $S$, and connectedness from
   `Subgroup.closure S = ⊤`.
3. **Proposition 3.1 (2)** (`connerMihalikGraph_endCount_eq_tildeEndCount`): Conner--Mihalik's
   identification of `(connerMihalikGraph S K).endCount` with `tildeEndCount G K` under standard
   Lean axioms.
4. **Definition 3.2** (`nonUnboundedSet`, `escapeRadius`, `escapeRadius_spec`):
   the escape radius $N(r)$ bounding norms outside the unique unbounded component of
   $\Lambda(S, K, G) \setminus B(r, K)$, its finiteness, and escape-walk connectivity.
5. **Geodesic lemmas** (`exists_geodesic_segment`, `exists_biinfinite_geodesic`,
   `nbhd_geodesic_inter_subset_ball`): Lemmas 3.3--3.5.

## Source correspondence

* Section 3 (L191--L197): `connerMihalikGraph`, `cosetNorm`, `cosetBall`, `cosetNbhd`,
  `connerMihalikGraph_smulIso`.
* Proposition 3.1 (1): `connerMihalikGraph_locallyFinite`, `connerMihalikGraph_connected`.
* Proposition 3.1 (2): `connerMihalikGraph_endCount_eq_tildeEndCount`.
* Definition 3.2: `nonUnboundedSet`, `escapeRadius`, `finite_nonUnboundedSet`,
  `escapeRadius_spec`.
* Lemma 3.3: `exists_geodesic_segment`.
* Lemma 3.4: `exists_biinfinite_geodesic`.
* Lemma 3.5: `nbhd_geodesic_inter_subset_ball`.
-/

public section

universe u

open Filter Function Set
open scoped Pointwise

namespace Papers.arxiv_1711_02251

/-! ### 1. Conner--Mihalik Coset Graph and Left G-Action Isometries -/

section CosetGraphDefs

variable {G : Type*} [Group G]

private lemma smul_subgroup_eq_of_mk_eq {K : Subgroup G} {g₁ g₂ : G}
    (h : (g₁ : G ⧸ K) = (g₂ : G ⧸ K)) : g₁ • (K : Set G) = g₂ • (K : Set G) := by
  have hmem : g₁⁻¹ * g₂ ∈ K := QuotientGroup.eq.mp h
  ext x
  simp only [Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe, smul_eq_mul]
  constructor
  · intro hx
    rw [show g₂⁻¹ * x = (g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * x) by group]
    exact K.mul_mem (K.inv_mem hmem) hx
  · intro hx
    rw [show g₁⁻¹ * x = (g₁⁻¹ * g₂) * (g₂⁻¹ * x) by group]
    exact K.mul_mem hmem hx

private lemma nonempty_smul_mul_singleton_inter_iff {K : Subgroup G} {g₁ g₂ s : G} :
    (g₁ • (K : Set G) * {s} ∩ g₂ • (K : Set G)).Nonempty ↔
      ∃ k ∈ K, ((g₁ * k * s : G) : G ⧸ K) = (g₂ : G ⧸ K) := by
  constructor
  · rintro ⟨x, ⟨_, ⟨k₁, hk₁, rfl⟩, _, rfl, rfl⟩, ⟨k₂, hk₂, h2⟩⟩
    simp only [smul_eq_mul] at h2 ⊢
    exact ⟨k₁, hk₁, h2 ▸ QuotientGroup.eq.mpr (by simpa using K.inv_mem hk₂)⟩
  · rintro ⟨k₁, hk₁, hmk⟩
    have hmem : (g₁ * k₁ * s)⁻¹ * g₂ ∈ K := QuotientGroup.eq.mp hmk
    refine ⟨g₁ * k₁ * s, ⟨g₁ * k₁, ⟨k₁, hk₁, rfl⟩, s, rfl, rfl⟩,
      ⟨((g₁ * k₁ * s)⁻¹ * g₂)⁻¹, K.inv_mem hmem, ?_⟩⟩
    simp only [smul_eq_mul]; group

private lemma nonempty_smul_mul_singleton_inter_symm {K : Subgroup G} {g₁ g₂ s : G} :
    (g₁ • (K : Set G) * {s} ∩ g₂ • (K : Set G)).Nonempty ↔
      (g₂ • (K : Set G) * {s⁻¹} ∩ g₁ • (K : Set G)).Nonempty := by
  constructor
  · rintro ⟨x, ⟨_, ⟨k₁, hk₁, rfl⟩, y, hy, rfl⟩, ⟨k₂, hk₂, h2⟩⟩
    rw [Set.mem_singleton_iff] at hy
    simp only [smul_eq_mul, hy] at h2 ⊢
    refine ⟨g₂ * k₂ * s⁻¹, ⟨g₂ * k₂, ⟨k₂, hk₂, rfl⟩, s⁻¹, rfl, rfl⟩, ⟨k₁, hk₁, ?_⟩⟩
    simp only [smul_eq_mul, h2]; group
  · rintro ⟨x, ⟨_, ⟨k₂, hk₂, rfl⟩, y, hy, rfl⟩, ⟨k₁, hk₁, h1⟩⟩
    rw [Set.mem_singleton_iff] at hy
    simp only [smul_eq_mul, hy] at h1 ⊢
    refine ⟨g₁ * k₁ * s, ⟨g₁ * k₁, ⟨k₁, hk₁, rfl⟩, s, rfl, rfl⟩, ⟨k₂, hk₂, ?_⟩⟩
    simp only [smul_eq_mul, h1]; group

private lemma nonempty_smul_mul_singleton_inter_doubleCoset {K : Subgroup G} {g₁ g₂ s : G} :
    (g₁ • (K : Set G) * {s} ∩ g₂ • (K : Set G)).Nonempty ↔
      g₁⁻¹ * g₂ ∈ (K : Set G) * {s} * (K : Set G) := by
  constructor
  · rintro ⟨x, ⟨_, ⟨k₁, hk₁, rfl⟩, y, hy, rfl⟩, ⟨k₂, hk₂, h2⟩⟩
    rw [Set.mem_singleton_iff] at hy
    simp only [smul_eq_mul, hy] at h2
    refine ⟨k₁ * s, ⟨k₁, hk₁, s, rfl, rfl⟩, k₂⁻¹, K.inv_mem hk₂, ?_⟩
    change k₁ * s * k₂⁻¹ = g₁⁻¹ * g₂
    rw [show k₁ * s * k₂⁻¹ = g₁⁻¹ * (g₁ * k₁ * s) * k₂⁻¹ by group, ← h2]; group
  · rintro ⟨_, ⟨k₁, hk₁, y, hy, rfl⟩, k₂, hk₂, hmul⟩
    rw [Set.mem_singleton_iff] at hy
    rw [hy] at hmul
    change k₁ * s * k₂ = g₁⁻¹ * g₂ at hmul
    refine ⟨g₁ * k₁ * s, ⟨g₁ * k₁, ⟨k₁, hk₁, rfl⟩, s, rfl, rfl⟩, ⟨k₂⁻¹, K.inv_mem hk₂, ?_⟩⟩
    simp only [smul_eq_mul]
    rw [show g₂ * k₂⁻¹ = g₁ * (g₁⁻¹ * g₂) * k₂⁻¹ by group, ← hmul]; group

/-- The Conner--Mihalik left coset graph $\Lambda(S, K, G)$ on `G ⧸ K`: distinct cosets `q₁ ≠ q₂`
are adjacent when there is `s ∈ S` with `g₁ K s ∩ g₂ K ≠ ∅` (symmetrized over endpoints, and
coinciding with the one-sided condition whenever `S⁻¹ ⊆ S`). -/
def connerMihalikGraph (S : Set G) (K : Subgroup G) : SimpleGraph (G ⧸ K) where
  Adj q₁ q₂ := q₁ ≠ q₂ ∧ ∃ s ∈ S,
    (∃ g₁ g₂ : G, (g₁ : G ⧸ K) = q₁ ∧ (g₂ : G ⧸ K) = q₂ ∧
      (g₁ • (K : Set G) * {s} ∩ g₂ • (K : Set G)).Nonempty) ∨
    (∃ g₁ g₂ : G, (g₁ : G ⧸ K) = q₂ ∧ (g₂ : G ⧸ K) = q₁ ∧
      (g₁ • (K : Set G) * {s} ∩ g₂ • (K : Set G)).Nonempty)
  symm := ⟨fun _ _ ⟨hne, s, hs, h⟩ ↦ ⟨hne.symm, s, hs, h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization in `connerMihalikGraph S K`. -/
@[simp] lemma connerMihalikGraph_adj (S : Set G) (K : Subgroup G) {q₁ q₂ : G ⧸ K} :
    (connerMihalikGraph S K).Adj q₁ q₂ ↔ q₁ ≠ q₂ ∧ ∃ s ∈ S,
      (∃ g₁ g₂ : G, (g₁ : G ⧸ K) = q₁ ∧ (g₂ : G ⧸ K) = q₂ ∧
        (g₁ • (K : Set G) * {s} ∩ g₂ • (K : Set G)).Nonempty) ∨
      (∃ g₁ g₂ : G, (g₁ : G ⧸ K) = q₂ ∧ (g₂ : G ⧸ K) = q₁ ∧
        (g₁ • (K : Set G) * {s} ∩ g₂ • (K : Set G)).Nonempty) := Iff.rfl

/-- When `S⁻¹ ⊆ S`, adjacency in `connerMihalikGraph S K` reduces to the one-sided condition
`g₁ K s ∩ g₂ K ≠ ∅`. -/
theorem connerMihalikGraph_adj_of_inv_subset {S : Set G} (hSymm : S⁻¹ ⊆ S) (K : Subgroup G)
    {q₁ q₂ : G ⧸ K} :
    (connerMihalikGraph S K).Adj q₁ q₂ ↔ q₁ ≠ q₂ ∧ ∃ s ∈ S,
      ∃ g₁ g₂ : G, (g₁ : G ⧸ K) = q₁ ∧ (g₂ : G ⧸ K) = q₂ ∧
        (g₁ • (K : Set G) * {s} ∩ g₂ • (K : Set G)).Nonempty := by
  rw [connerMihalikGraph_adj]
  refine and_congr_right' ⟨?_, fun ⟨s, hs, h⟩ ↦ ⟨s, hs, Or.inl h⟩⟩
  rintro ⟨s, hs, h | ⟨g₁, g₂, hq₂, hq₁, hne⟩⟩
  · exact ⟨s, hs, h⟩
  · exact ⟨s⁻¹, hSymm (by simpa using hs), g₂, g₁, hq₁, hq₂,
      nonempty_smul_mul_singleton_inter_symm.mp hne⟩

/-- Adding inverses to `S` does not change `connerMihalikGraph S K`. -/
theorem connerMihalikGraph_union_inv (S : Set G) (K : Subgroup G) :
    connerMihalikGraph (S ∪ S⁻¹) K = connerMihalikGraph S K := by
  ext q₁ q₂
  simp only [connerMihalikGraph_adj]
  refine and_congr_right' ⟨?_, fun ⟨s, hs, h⟩ ↦ ⟨s, Or.inl hs, h⟩⟩
  rintro ⟨s, hs | hs, h | ⟨g₁, g₂, hq₂, hq₁, hne⟩⟩
  · exact ⟨s, hs, Or.inl h⟩
  · exact ⟨s, hs, Or.inr ⟨g₁, g₂, hq₂, hq₁, hne⟩⟩
  · obtain ⟨g₁, g₂, hq₁, hq₂, hne⟩ := h
    exact ⟨s⁻¹, Set.mem_inv.mp hs, Or.inr ⟨g₂, g₁, hq₂, hq₁,
      nonempty_smul_mul_singleton_inter_symm.mp hne⟩⟩
  · exact ⟨s⁻¹, Set.mem_inv.mp hs, Or.inl ⟨g₂, g₁, hq₁, hq₂,
      nonempty_smul_mul_singleton_inter_symm.mp hne⟩⟩

/-- Adjacency between explicit cosets `(g₁ : G ⧸ K)` and `(g₂ : G ⧸ K)` when `S⁻¹ ⊆ S`. -/
theorem connerMihalikGraph_adj_mk_iff {S : Set G} (hSymm : S⁻¹ ⊆ S) (K : Subgroup G) {g₁ g₂ : G} :
    (connerMihalikGraph S K).Adj (g₁ : G ⧸ K) (g₂ : G ⧸ K) ↔
      (g₁ : G ⧸ K) ≠ (g₂ : G ⧸ K) ∧
        ∃ s ∈ S, (g₁ • (K : Set G) * {s} ∩ g₂ • (K : Set G)).Nonempty := by
  rw [connerMihalikGraph_adj_of_inv_subset hSymm]
  refine and_congr_right' ⟨?_, fun ⟨s, hs, h⟩ ↦ ⟨s, hs, g₁, g₂, rfl, rfl, h⟩⟩
  rintro ⟨s, hs, g₁', g₂', h1, h2, hne⟩
  refine ⟨s, hs, ?_⟩
  rwa [smul_subgroup_eq_of_mk_eq h1, smul_subgroup_eq_of_mk_eq h2] at hne

/-- Equivalent coset-representative characterization of adjacency in `connerMihalikGraph S K`. -/
theorem connerMihalikGraph_adj_mk_iff_exists_mul {S : Set G} (hSymm : S⁻¹ ⊆ S) (K : Subgroup G)
    {g₁ g₂ : G} :
    (connerMihalikGraph S K).Adj (g₁ : G ⧸ K) (g₂ : G ⧸ K) ↔
      (g₁ : G ⧸ K) ≠ (g₂ : G ⧸ K) ∧
        ∃ s ∈ S, ∃ k ∈ K, ((g₁ * k * s : G) : G ⧸ K) = (g₂ : G ⧸ K) := by
  rw [connerMihalikGraph_adj_mk_iff hSymm]
  exact and_congr_right' (exists_congr fun s ↦ and_congr_right fun _ ↦
    nonempty_smul_mul_singleton_inter_iff)

/-- Double-coset characterization of adjacency in `connerMihalikGraph S K` when `S⁻¹ ⊆ S`. -/
theorem connerMihalikGraph_adj_mk_iff_mem_doubleCoset {S : Set G} (hSymm : S⁻¹ ⊆ S) (K : Subgroup G)
    {g₁ g₂ : G} :
    (connerMihalikGraph S K).Adj (g₁ : G ⧸ K) (g₂ : G ⧸ K) ↔
      (g₁ : G ⧸ K) ≠ (g₂ : G ⧸ K) ∧ ∃ s ∈ S, g₂⁻¹ * g₁ ∈ (K : Set G) * {s} * (K : Set G) := by
  rw [connerMihalikGraph_adj_mk_iff hSymm]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨s, hs, hne⟩
    exact ⟨s⁻¹, hSymm (by simpa using hs),
      nonempty_smul_mul_singleton_inter_doubleCoset.mp
        (nonempty_smul_mul_singleton_inter_symm.mp hne)⟩
  · rintro ⟨s, hs, hmem⟩
    exact ⟨s⁻¹, hSymm (by simpa using hs),
      nonempty_smul_mul_singleton_inter_symm.mp
        (nonempty_smul_mul_singleton_inter_doubleCoset.mpr hmem)⟩

/-- The word norm $|q| := d(K, q)$ in $\Lambda(S, K, G)$. -/
noncomputable def cosetNorm (S : Set G) (K : Subgroup G) (q : G ⧸ K) : ℕ :=
  (connerMihalikGraph S K).dist ((1 : G) : G ⧸ K) q

lemma cosetNorm_def (S : Set G) (K : Subgroup G) (q : G ⧸ K) :
    cosetNorm S K q = (connerMihalikGraph S K).dist ((1 : G) : G ⧸ K) q := by rfl

@[simp] lemma cosetNorm_one (S : Set G) (K : Subgroup G) :
    cosetNorm S K ((1 : G) : G ⧸ K) = 0 := SimpleGraph.dist_self

theorem cosetNorm_eq_zero_iff {S : Set G} {K : Subgroup G}
    (hconn : (connerMihalikGraph S K).Connected) {q : G ⧸ K} :
    cosetNorm S K q = 0 ↔ q = ((1 : G) : G ⧸ K) := by
  rw [cosetNorm_def, SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
  simp [hconn.preconnected _, eq_comm]

/-- The closed $r$-ball $B(r, q)$ around `q` in $\Lambda(S, K, G)$. -/
def cosetBall (S : Set G) (K : Subgroup G) (r : ℕ) (q : G ⧸ K) : Set (G ⧸ K) :=
  { x : G ⧸ K | ∃ p : (connerMihalikGraph S K).Walk q x, p.length ≤ r }

lemma cosetBall_def (S : Set G) (K : Subgroup G) (r : ℕ) (q : G ⧸ K) :
    cosetBall S K r q =
      { x : G ⧸ K | ∃ p : (connerMihalikGraph S K).Walk q x, p.length ≤ r } := by rfl

@[simp] lemma mem_cosetBall_iff {S : Set G} {K : Subgroup G} {r : ℕ} {q x : G ⧸ K} :
    x ∈ cosetBall S K r q ↔ ∃ p : (connerMihalikGraph S K).Walk q x, p.length ≤ r := Iff.rfl

theorem mem_cosetBall_iff_dist_le {S : Set G} {K : Subgroup G}
    (hconn : (connerMihalikGraph S K).Connected) {r : ℕ} {q x : G ⧸ K} :
    x ∈ cosetBall S K r q ↔ (connerMihalikGraph S K).dist q x ≤ r := by
  refine ⟨fun ⟨p, hp⟩ ↦ (SimpleGraph.dist_le p).trans hp, fun hle ↦ ?_⟩
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist q x
  exact ⟨p, hp.symm ▸ hle⟩

theorem mem_cosetBall_one_iff {S : Set G} {K : Subgroup G}
    (hconn : (connerMihalikGraph S K).Connected) {r : ℕ} {x : G ⧸ K} :
    x ∈ cosetBall S K r ((1 : G) : G ⧸ K) ↔ cosetNorm S K x ≤ r :=
  mem_cosetBall_iff_dist_le hconn

/-- The closed $L$-neighborhood $\mathcal{N}_L(T)$ of a subset `T ⊆ G ⧸ K` in $\Lambda(S, K, G)$. -/
def cosetNbhd (S : Set G) (K : Subgroup G) (L : ℕ) (T : Set (G ⧸ K)) : Set (G ⧸ K) :=
  { q : G ⧸ K | ∃ t ∈ T, ∃ p : (connerMihalikGraph S K).Walk q t, p.length ≤ L }

lemma cosetNbhd_def (S : Set G) (K : Subgroup G) (L : ℕ) (T : Set (G ⧸ K)) :
    cosetNbhd S K L T =
      { q : G ⧸ K | ∃ t ∈ T, ∃ p : (connerMihalikGraph S K).Walk q t, p.length ≤ L } := by rfl

@[simp] lemma mem_cosetNbhd_iff {S : Set G} {K : Subgroup G} {L : ℕ} {T : Set (G ⧸ K)}
    {q : G ⧸ K} :
    q ∈ cosetNbhd S K L T ↔
      ∃ t ∈ T, ∃ p : (connerMihalikGraph S K).Walk q t, p.length ≤ L := Iff.rfl

theorem mem_cosetNbhd_iff_dist_le {S : Set G} {K : Subgroup G}
    (hconn : (connerMihalikGraph S K).Connected) {L : ℕ} {T : Set (G ⧸ K)} {q : G ⧸ K} :
    q ∈ cosetNbhd S K L T ↔ ∃ t ∈ T, (connerMihalikGraph S K).dist q t ≤ L := by
  refine ⟨fun ⟨t, ht, p, hp⟩ ↦ ⟨t, ht, (SimpleGraph.dist_le p).trans hp⟩, fun ⟨t, ht, hle⟩ ↦ ?_⟩
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist q t
  exact ⟨t, ht, p, hp.symm ▸ hle⟩

theorem cosetBall_eq_cosetNbhd_singleton (S : Set G) (K : Subgroup G) (r : ℕ) (q : G ⧸ K) :
    cosetBall S K r q = cosetNbhd S K r {q} := by
  ext x
  simp only [mem_cosetBall_iff, mem_cosetNbhd_iff, Set.mem_singleton_iff, exists_eq_left]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.reverse, by simpa using hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.reverse, by simpa using hp⟩⟩

/-- Left multiplication by `g : G` on `G ⧸ K` is a graph automorphism of
`connerMihalikGraph S K`. -/
def connerMihalikGraph_smulIso (S : Set G) (K : Subgroup G) (g : G) :
    connerMihalikGraph S K ≃g connerMihalikGraph S K where
  toEquiv := MulAction.toPerm g
  map_rel_iff' {q₁ q₂} := by
    have hside : ∀ (q₁ q₂ : G ⧸ K) (s : G),
        (∃ g₁ g₂ : G, (g₁ : G ⧸ K) = g • q₁ ∧ (g₂ : G ⧸ K) = g • q₂ ∧
          (g₁ • (K : Set G) * {s} ∩ g₂ • (K : Set G)).Nonempty) ↔
        (∃ g₁ g₂ : G, (g₁ : G ⧸ K) = q₁ ∧ (g₂ : G ⧸ K) = q₂ ∧
          (g₁ • (K : Set G) * {s} ∩ g₂ • (K : Set G)).Nonempty) := fun q₁ q₂ s ↦ by
      constructor
      · rintro ⟨g₁, g₂, h1, h2, hne⟩
        refine ⟨g⁻¹ * g₁, g⁻¹ * g₂, ?_, ?_, ?_⟩
        · change g⁻¹ • (g₁ : G ⧸ K) = q₁; rw [h1, inv_smul_smul]
        · change g⁻¹ • (g₂ : G ⧸ K) = q₂; rw [h2, inv_smul_smul]
        · obtain ⟨k, hk, hmk⟩ := nonempty_smul_mul_singleton_inter_iff.mp hne
          refine nonempty_smul_mul_singleton_inter_iff.mpr ⟨k, hk, ?_⟩
          have hsmul : g⁻¹ • ((g₁ * k * s : G) : G ⧸ K) = g⁻¹ • (g₂ : G ⧸ K) :=
            congrArg (g⁻¹ • ·) hmk
          change ((g⁻¹ * (g₁ * k * s) : G) : G ⧸ K) = ((g⁻¹ * g₂ : G) : G ⧸ K) at hsmul
          simpa only [mul_assoc] using hsmul
      · rintro ⟨g₁, g₂, h1, h2, hne⟩
        refine ⟨g * g₁, g * g₂, ?_, ?_, ?_⟩
        · change g • (g₁ : G ⧸ K) = g • q₁; rw [h1]
        · change g • (g₂ : G ⧸ K) = g • q₂; rw [h2]
        · obtain ⟨k, hk, hmk⟩ := nonempty_smul_mul_singleton_inter_iff.mp hne
          refine nonempty_smul_mul_singleton_inter_iff.mpr ⟨k, hk, ?_⟩
          have hsmul : g • ((g₁ * k * s : G) : G ⧸ K) = g • (g₂ : G ⧸ K) :=
            congrArg (g • ·) hmk
          change ((g * (g₁ * k * s) : G) : G ⧸ K) = ((g * g₂ : G) : G ⧸ K) at hsmul
          simpa only [mul_assoc] using hsmul
    simp only [MulAction.toPerm_apply, connerMihalikGraph_adj, ne_eq,
      (MulAction.injective g).ne_iff]
    refine and_congr_right' (exists_congr fun s ↦ and_congr_right fun _ ↦ ?_)
    exact or_congr (hside q₁ q₂ s) (hside q₂ q₁ s)

@[simp] lemma connerMihalikGraph_smulIso_apply (S : Set G) (K : Subgroup G) (g : G)
    (q : G ⧸ K) : connerMihalikGraph_smulIso S K g q = g • q := by rfl

@[simp] lemma connerMihalikGraph_smulIso_symm_apply (S : Set G) (K : Subgroup G) (g : G)
    (q : G ⧸ K) : (connerMihalikGraph_smulIso S K g).symm q = g⁻¹ • q := by rfl

/-- Left `G`-multiplication preserves distances in `connerMihalikGraph S K`. -/
@[simp] theorem connerMihalikGraph_dist_smul (S : Set G) (K : Subgroup G) (g : G)
    (q₁ q₂ : G ⧸ K) :
    (connerMihalikGraph S K).dist (g • q₁) (g • q₂) = (connerMihalikGraph S K).dist q₁ q₂ :=
  (connerMihalikGraph_smulIso S K g).dist_eq q₁ q₂

theorem cosetNorm_inv_smul (S : Set G) (K : Subgroup G) (g : G) (q : G ⧸ K) :
    cosetNorm S K (g⁻¹ • q) = (connerMihalikGraph S K).dist (g : G ⧸ K) q := by
  have hg1 : g • ((1 : G) : G ⧸ K) = (g : G ⧸ K) := by
    change ((g * 1 : G) : G ⧸ K) = (g : G ⧸ K); rw [mul_one]
  calc cosetNorm S K (g⁻¹ • q)
      = (connerMihalikGraph S K).dist (g • ((1 : G) : G ⧸ K)) (g • (g⁻¹ • q)) :=
        (connerMihalikGraph_dist_smul S K g ((1 : G) : G ⧸ K) (g⁻¹ • q)).symm
    _ = (connerMihalikGraph S K).dist (g : G ⧸ K) q := by rw [hg1, smul_inv_smul]

theorem finite_cosetBall {S : Set G} {K : Subgroup G}
    (hLF : (connerMihalikGraph S K).LocallyFinite) (r : ℕ) (q : G ⧸ K) :
    (cosetBall S K r q).Finite := by
  induction r with
  | zero =>
    exact (Set.finite_singleton q).subset fun _ ⟨p, hp⟩ ↦
      (SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.mp hp)).symm
  | succ r ih =>
    have hsub : cosetBall S K (r + 1) q ⊆
        cosetBall S K r q ∪ ⋃ x ∈ cosetBall S K r q, (connerMihalikGraph S K).neighborSet x := by
      rintro y ⟨p, hp⟩
      cases hrev : p.reverse with
      | nil => exact Or.inl ⟨.nil, Nat.zero_le r⟩
      | @cons _ w _ hadj p' =>
        have hlen : p'.length ≤ r := by
          have hl := congrArg SimpleGraph.Walk.length hrev
          rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at hl
          omega
        exact Or.inr (Set.mem_biUnion ⟨p'.reverse, by simpa using hlen⟩ hadj.symm)
    refine (ih.union (ih.biUnion fun x _ ↦ ?_)).subset hsub
    exact ((connerMihalikGraph S K).neighborFinset x).finite_toSet.subset fun _ h ↦ by simpa using h

theorem smul_cosetBall_subset {S : Set G} {K : Subgroup G}
    (hconn : (connerMihalikGraph S K).Connected) (g : G) (L : ℕ) :
    g • cosetBall S K L ((1 : G) : G ⧸ K) ⊆
      cosetBall S K (cosetNorm S K (g : G ⧸ K) + L) ((1 : G) : G ⧸ K) := by
  rintro x ⟨y, hy, rfl⟩
  rw [mem_cosetBall_one_iff hconn] at hy ⊢
  have hg1 : (g : G ⧸ K) = g • ((1 : G) : G ⧸ K) := by
    change (g : G ⧸ K) = ((g * 1 : G) : G ⧸ K); rw [mul_one]
  have htri := hconn.dist_triangle (u := ((1 : G) : G ⧸ K)) (v := (g : G ⧸ K)) (w := g • y)
  have hdy : (connerMihalikGraph S K).dist (g : G ⧸ K) (g • y) = cosetNorm S K y := by
    rw [hg1, connerMihalikGraph_dist_smul, cosetNorm_def]
  rw [hdy, ← cosetNorm_def, ← cosetNorm_def] at htri
  exact htri.trans (Nat.add_le_add_left hy _)

end CosetGraphDefs

/-! ### 2. Local Finiteness and Connectedness (Proposition 3.1 (1)) -/

section LocallyFiniteAndConnected

variable {G : Type*} [Group G]

/-- **Proposition 3.1 (1), local finiteness**: if `K` is commensurated in `G` and `S` is finite,
then `connerMihalikGraph S K` is locally finite. -/
@[instance_reducible] noncomputable def connerMihalikGraph_locallyFinite
    {S : Set G} {K : Subgroup G}
    (hComm : Subgroup.Commensurable.commensurator K = ⊤) (hFin : S.Finite) :
    (connerMihalikGraph S K).LocallyFinite := by
  classical
  have hcov_pair := (commensurator_eq_top_iff_exists_finset_mul_subset K).mp hComm
  have hFin' : (S ∪ S⁻¹).Finite := hFin.union hFin.inv
  intro q
  let g : G := Quotient.out q
  have hgq : (g : G ⧸ K) = q := Quotient.out_eq' q
  let U : Set (G ⧸ K) := ⋃ s ∈ (S ∪ S⁻¹),
    (fun x : G ↦ ((g * x : G) : G ⧸ K)) '' ((hcov_pair s).choose : Set G)
  have hU_fin : U.Finite := hFin'.biUnion fun s _ ↦ (hcov_pair s).choose.finite_toSet.image _
  have hsub : (connerMihalikGraph S K).neighborSet (g : G ⧸ K) ⊆ U := by
    intro q' hq'
    rcases (connerMihalikGraph_adj S K).mp hq' with ⟨_, s, hs, hdir⟩
    have hex : ∃ s' ∈ S ∪ S⁻¹, ∃ k₁ ∈ K, ((g * k₁ * s' : G) : G ⧸ K) = q' := by
      rcases hdir with ⟨g₁, g₂, h1, h2, hne⟩ | ⟨g₁, g₂, h2, h1, hne⟩
      · rw [smul_subgroup_eq_of_mk_eq h1] at hne
        obtain ⟨k₁, hk₁, hmk⟩ := nonempty_smul_mul_singleton_inter_iff.mp hne
        exact ⟨s, Or.inl hs, k₁, hk₁, hmk.trans h2⟩
      · have hne' := nonempty_smul_mul_singleton_inter_symm.mp hne
        rw [smul_subgroup_eq_of_mk_eq h1] at hne'
        obtain ⟨k₁, hk₁, hmk⟩ := nonempty_smul_mul_singleton_inter_iff.mp hne'
        exact ⟨s⁻¹, Or.inr (Set.mem_inv.mpr (by simpa using hs)), k₁, hk₁, hmk.trans h2⟩
    obtain ⟨s', hs', k₁, hk₁, hmk⟩ := hex
    obtain ⟨x, hxF, k', hk', hks⟩ := (hcov_pair s').choose_spec k₁ hk₁
    refine Set.mem_iUnion₂.mpr ⟨s', hs', x, hxF, ?_⟩
    rw [← hmk, ← show (g * x) * k' = g * k₁ * s' by rw [mul_assoc, ← hks, mul_assoc]]
    exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using hk')
  rw [← hgq]
  exact (hU_fin.subset hsub).fintype

/-- **Proposition 3.1 (1), connectedness**: if `S` generates `G`, then `connerMihalikGraph S K`
is connected. -/
theorem connerMihalikGraph_connected {S : Set G} {K : Subgroup G}
    (hGen : Subgroup.closure S = ⊤) : (connerMihalikGraph S K).Connected := by
  have hreach_one : ∀ g : G,
      (connerMihalikGraph S K).Reachable ((1 : G) : G ⧸ K) (g : G ⧸ K) := fun g ↦ by
    have hg : g ∈ Subgroup.closure S := by rw [hGen]; trivial
    refine Subgroup.closure_induction_right
      (p := fun (x : G) _ ↦ (connerMihalikGraph S K).Reachable ((1 : G) : G ⧸ K) (x : G ⧸ K))
      (SimpleGraph.Reachable.refl _) ?_ ?_ hg
    · intro x _ s hs ih
      by_cases heq : (x : G ⧸ K) = ((x * s : G) : G ⧸ K)
      · rwa [← heq]
      · exact ih.trans (SimpleGraph.Adj.reachable ((connerMihalikGraph_adj S K).mpr
          ⟨heq, s, hs, Or.inl ⟨x, x * s, rfl, rfl,
            nonempty_smul_mul_singleton_inter_iff.mpr ⟨1, K.one_mem, by simp⟩⟩⟩))
    · intro x _ s hs ih
      by_cases heq : (x : G ⧸ K) = ((x * s⁻¹ : G) : G ⧸ K)
      · rwa [← heq]
      · exact ih.trans (SimpleGraph.Adj.reachable ((connerMihalikGraph_adj S K).mpr
          ⟨heq, s, hs, Or.inr ⟨x * s⁻¹, x, rfl, rfl,
            nonempty_smul_mul_singleton_inter_iff.mpr ⟨1, K.one_mem, by simp⟩⟩⟩))
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  exact (hreach_one g₁).symm.trans (hreach_one g₂)

end LocallyFiniteAndConnected

/-! ### 3. Number of Ends of $\Lambda(S, K, G)$ (Proposition 3.1 (2)) -/

section EndCountEquality

private def dartBoundary {V : Type u} (Γ : SimpleGraph V) (f : V → ZMod 2) : Set Γ.Dart :=
  { d : Γ.Dart | f d.fst ≠ f d.snd }

private def almostInvSubmodule {V : Type u} (Γ : SimpleGraph V) :
    Submodule (ZMod 2) (V → ZMod 2) where
  carrier := { f : V → ZMod 2 | (dartBoundary Γ f).Finite }
  add_mem' {f₁ f₂} hf₁ hf₂ := (hf₁.union hf₂).subset fun d hd ↦ by
    by_contra hnot
    simp only [Set.mem_union, dartBoundary, Set.mem_ofPred_eq, not_or, not_ne_iff] at hnot
    exact hd (by simp only [Pi.add_apply, hnot.1, hnot.2])
  zero_mem' := by change ({ d : Γ.Dart | (0 : ZMod 2) ≠ 0 }).Finite; simp
  smul_mem' a {f} hf := hf.subset fun d hd ↦ by
    change (a • f) d.fst ≠ (a • f) d.snd at hd
    intro heq; exact hd (by simp only [Pi.smul_apply, heq])

private def finSuppSubmodule (V : Type u) : Submodule (ZMod 2) (V → ZMod 2) where
  carrier := { f : V → ZMod 2 | (Function.support f).Finite }
  add_mem' {f₁ f₂} hf₁ hf₂ := (hf₁.union hf₂).subset (Function.support_add f₁ f₂)
  zero_mem' := by simp
  smul_mem' a {f} hf := hf.subset fun v hv ↦ by
    change a • f v ≠ 0 at hv; intro hf0; exact hv (by simp [hf0])

private lemma finite_dart_fst_mem {V : Type u} (Γ : SimpleGraph V) [Γ.LocallyFinite]
    {S : Set V} (hS : S.Finite) : { d : Γ.Dart | d.fst ∈ S }.Finite := by
  let σ : { d : Γ.Dart // d.fst ∈ S } → Σ u : S, Γ.neighborSet u.1 :=
    fun ⟨d, hd⟩ ↦ ⟨⟨d.fst, hd⟩, ⟨d.snd, d.adj⟩⟩
  have hσ_inj : Function.Injective σ := by
    rintro ⟨⟨⟨u₁, v₁⟩, hadj₁⟩, _⟩ ⟨⟨⟨u₂, v₂⟩, hadj₂⟩, _⟩ h
    simp only [σ, Sigma.mk.inj_iff] at h
    obtain ⟨h1, h2⟩ := h
    have hu : u₁ = u₂ := congrArg Subtype.val h1
    subst hu
    have hv : v₁ = v₂ := congrArg Subtype.val (eq_of_heq h2)
    subst hv
    rfl
  have : Finite S := hS.to_subtype
  have : ∀ u : S, Finite (Γ.neighborSet u.1) := fun u ↦
    ((Γ.neighborFinset u.1).finite_toSet.subset (fun _ hz ↦ by simpa using hz)).to_subtype
  have : Finite { d : Γ.Dart // d.fst ∈ S } := Finite.of_injective σ hσ_inj
  exact Set.toFinite _

private abbrev FiniteBoundarySub {V : Type u} (Γ : SimpleGraph V) :
    Submodule (ZMod 2) (almostInvSubmodule Γ) :=
  (finSuppSubmodule V).comap (almostInvSubmodule Γ).subtype

private abbrev FiniteBoundaryQuot {V : Type u} (Γ : SimpleGraph V) : Type u :=
  almostInvSubmodule Γ ⧸ FiniteBoundarySub Γ

private lemma comp_indicator_mem_almostInv {V : Type u} (Γ : SimpleGraph V) [Γ.LocallyFinite]
    {K : Set V} (hK : K.Finite) (C : Γ.ComponentCompl K)
    [∀ v : V, Decidable (v ∈ (C : Set V))] :
    (fun v : V ↦ if v ∈ (C : Set V) then (1 : ZMod 2) else 0) ∈ almostInvSubmodule Γ := by
  have hD := finite_dart_fst_mem Γ hK
  refine (hD.union (hD.image SimpleGraph.Dart.symm)).subset fun d hd ↦ ?_
  change (if d.fst ∈ (C : Set V) then (1 : ZMod 2) else 0) ≠
    (if d.snd ∈ (C : Set V) then (1 : ZMod 2) else 0) at hd
  by_cases h1 : d.fst ∈ (C : Set V)
  · refine Or.inr ⟨d.symm, ?_, d.symm_symm⟩
    change d.snd ∈ K; by_contra hd2K
    have h2 := SimpleGraph.ComponentCompl.mem_of_adj _ _ h1 hd2K d.adj
    exact hd (by simp [h1, h2])
  · by_cases h2 : d.snd ∈ (C : Set V)
    · refine Or.inl ?_; change d.fst ∈ K; by_contra hd1K
      exact h1 (SimpleGraph.ComponentCompl.mem_of_adj _ _ h2 hd1K d.adj.symm)
    · simp only [h1, h2, ↓reduceIte, ne_eq, not_true_eq_false] at hd

private lemma enat_eq_of_forall_nat_le {a b : ℕ∞}
    (h : ∀ n : ℕ, (n : ℕ∞) ≤ a ↔ (n : ℕ∞) ≤ b) : a = b := by
  cases a with
  | top =>
    symm; by_contra hne
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
    have h1 := (h (k + 1)).mp le_top; rw [← hk] at h1
    exact absurd (Nat.cast_le.mp h1) (by omega)
  | coe m =>
    cases b with
    | top => exact absurd (Nat.cast_le.mp ((h (m + 1)).mpr le_top)) (by omega)
    | coe k =>
      exact congrArg Nat.cast (le_antisymm
        (Nat.cast_le.mp ((h m).mp le_rfl)) (Nat.cast_le.mp ((h k).mpr le_rfl)))

private lemma nat_le_endCount_iff_dimZ2 {V : Type u} (Γ : SimpleGraph V) [Γ.LocallyFinite]
    (hconn : Γ.Connected) (m : ℕ) :
    ((m + 1 : ℕ) : ℕ∞) ≤ Γ.endCount ↔ ((m + 1 : ℕ) : ℕ∞) ≤ dimZ2 (FiniteBoundaryQuot Γ) := by
  classical
  have hpre : Fact Γ.Preconnected := ⟨hconn.preconnected⟩
  constructor
  · intro hm
    have hexK : ∃ K : Finset V, ((m + 1 : ℕ) : ℕ∞) ≤
        ENat.card { C : Γ.ComponentCompl (K : Set V) // (C : Set V).Infinite } := by
      by_contra hnone; push Not at hnone
      have hle : Γ.endCount ≤ (m : ℕ∞) := SimpleGraph.endCount_le_iff.mpr fun K ↦ by
        have hlt := hnone K
        cases hc : ENat.card { C : Γ.ComponentCompl (K : Set V) // (C : Set V).Infinite } with
        | top => simp [hc] at hlt
        | coe r => rw [hc, Nat.cast_lt] at hlt; exact Nat.cast_le.mpr (by omega)
      exact absurd (Nat.cast_le.mp (hm.trans hle)) (by omega)
    obtain ⟨K, hK⟩ := hexK
    let ι := { C : Γ.ComponentCompl (K : Set V) // (C : Set V).Infinite }
    have : Finite (Γ.ComponentCompl (K : Set V)) := Γ.componentCompl_finite K
    have : Fintype ι := Fintype.ofFinite ι
    rw [ENat.card_eq_coe_fintype_card, Nat.cast_le] at hK
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (m + 1)) (β := ι) (by simpa)
    let g₀ : Fin (m + 1) → almostInvSubmodule Γ := fun i ↦
      ⟨fun x ↦ if x ∈ ((e i).1 : Set V) then (1 : ZMod 2) else 0,
        comp_indicator_mem_almostInv Γ K.finite_toSet (e i).1⟩
    let v : Fin (m + 1) → FiniteBoundaryQuot Γ := fun i ↦ Submodule.Quotient.mk (g₀ i)
    have hv_ind : LinearIndependent (ZMod 2) v := by
      rw [Fintype.linearIndependent_iff]; intro c hc j
      have hmem : ∑ i : Fin (m + 1), c i • g₀ i ∈ FiniteBoundarySub Γ := by
        rw [← Submodule.Quotient.mk_eq_zero]
        have hmk : (Submodule.Quotient.mk (∑ i : Fin (m + 1), c i • g₀ i) : FiniteBoundaryQuot Γ) =
            ∑ i : Fin (m + 1), c i • v i := by
          change (FiniteBoundarySub Γ).mkQ (∑ i : Fin (m + 1), c i • g₀ i) =
            ∑ i : Fin (m + 1), c i • (FiniteBoundarySub Γ).mkQ (g₀ i)
          simp only [map_sum, map_smul]
        rw [hmk]; exact hc
      by_contra hcj
      refine (e j).2 (hmem.subset fun x hx ↦ ?_)
      change (∑ i : Fin (m + 1), c i • g₀ i).1 x ≠ 0
      rw [Submodule.coe_sum, Finset.sum_apply]
      have hsum : (∑ i : Fin (m + 1), (c i • g₀ i).1 x) = c j := by
        rw [Finset.sum_eq_single j]
        · simp only [g₀, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, hx, ↓reduceIte, mul_one]
        · intro i _ hij
          have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
          have hnot : x ∉ ((e i).1 : Set V) :=
            Set.disjoint_left.mp (SimpleGraph.ComponentCompl.pairwise_disjoint hne).symm hx
          simp only [g₀, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, hnot, ↓reduceIte, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hsum]; exact hcj
    have hcard : ((m + 1 : ℕ) : Cardinal.{u}) ≤ Module.rank (ZMod 2) (FiniteBoundaryQuot Γ) :=
      Module.le_rank_iff.mpr ⟨v, hv_ind⟩
    have hle := OrderHomClass.mono Cardinal.toENat hcard
    rwa [map_natCast, ← dimZ2_def] at hle
  · intro hm
    rw [dimZ2_def] at hm
    have hcard : ((m + 1 : ℕ) : Cardinal.{u}) ≤ Module.rank (ZMod 2) (FiniteBoundaryQuot Γ) := by
      by_cases hc : Module.rank (ZMod 2) (FiniteBoundaryQuot Γ) < Cardinal.aleph0
      · obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp hc
        rw [hk, map_natCast, Nat.cast_le] at hm; rw [hk, Nat.cast_le]; exact hm
      · exact (Cardinal.natCast_lt_aleph0 (n := m + 1)).le.trans (not_lt.mp hc)
    obtain ⟨v, hv_ind⟩ := Module.le_rank_iff.mp hcard
    let f : Fin (m + 1) → almostInvSubmodule Γ := fun i ↦ Quotient.out (v i)
    let K : Finset V :=
      Finset.univ.biUnion fun i ↦ (((f i).2).image (fun d : Γ.Dart ↦ d.fst)).toFinset
    have hconst : ∀ (i : Fin (m + 1)) (C : Γ.ComponentCompl (K : Set V)),
        ∀ u ∈ (C : Set V), ∀ w ∈ (C : Set V), (f i).1 u = (f i).1 w := by
      intro i C u hu w hw
      obtain ⟨p, hp⟩ := SimpleGraph.ComponentCompl.exists_walk_mem hu hw
      induction p with
      | nil => rfl
      | @cons a b _ hadj _ ih =>
        have haK : a ∉ (K : Set V) := C.notMem_of_mem (hp a (by simp))
        have hstep : (f i).1 a = (f i).1 b := by
          by_contra hne
          refine haK (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩))
          exact (((f i).2).image (fun d : Γ.Dart ↦ d.fst)).mem_toFinset.mpr
            ⟨⟨(a, b), hadj⟩, hne, rfl⟩
        exact hstep.trans (ih (hp b (by simp)) hw fun z hz ↦ hp z (by simp [hz]))
    have : Finite (Γ.ComponentCompl (K : Set V)) := Γ.componentCompl_finite K
    let ι := { C : Γ.ComponentCompl (K : Set V) // (C : Set V).Infinite }
    have : Fintype ι := Fintype.ofFinite ι
    let ψ : ι → FiniteBoundaryQuot Γ := fun C ↦
      Submodule.Quotient.mk ⟨fun x ↦ if x ∈ (C.1 : Set V) then (1 : ZMod 2) else 0,
        comp_indicator_mem_almostInv Γ K.finite_toSet C.1⟩
    let S := Submodule.span (ZMod 2) (Set.range ψ)
    have hv_mem : ∀ i : Fin (m + 1), v i ∈ S := by
      intro i
      let c : ι → ZMod 2 := fun C ↦ (f i).1 C.1.nonempty.choose
      let g : almostInvSubmodule Γ := ∑ C : ι, c C •
        ⟨fun x ↦ if x ∈ (C.1 : Set V) then (1 : ZMod 2) else 0,
          comp_indicator_mem_almostInv Γ K.finite_toSet C.1⟩
      have hdiff : (f i) - g ∈ FiniteBoundarySub Γ := by
        change (Function.support ((f i).1 - g.1)).Finite
        refine (K.finite_toSet.union
          ((Set.toFinite { C : Γ.ComponentCompl (K : Set V) | (C : Set V).Finite }).biUnion
            fun C hC ↦ hC)).subset fun x hx ↦ ?_
        by_contra hx_not
        have hxK : x ∉ (K : Set V) := fun h ↦ hx_not (Or.inl h)
        let Cx := Γ.componentComplMk hxK
        have hxCx : x ∈ Cx := Γ.componentComplMk_mem hxK
        have hCx_inf : (Cx : Set V).Infinite := fun hf ↦ hx_not (Or.inr (Set.mem_biUnion hf hxCx))
        let Cx' : ι := ⟨Cx, hCx_inf⟩
        have hg_x : g.1 x = (f i).1 Cx.nonempty.choose := by
          have hg_sum : g.1 x = ∑ C : ι,
              c C * (if x ∈ (C.1 : Set V) then (1 : ZMod 2) else 0) := by simp [g]
          rw [hg_sum, Finset.sum_eq_single Cx']
          · have hmem : x ∈ (Cx'.1 : Set V) := hxCx
            simp [c, hmem]
          · intro C _ hne
            have hdisj : C.1 ≠ Cx := fun h ↦ hne (Subtype.ext h)
            have hnot : x ∉ (C.1 : Set V) :=
              Set.disjoint_left.mp (SimpleGraph.ComponentCompl.pairwise_disjoint hdisj).symm hxCx
            simp [hnot]
          · intro hm'; exact absurd (Finset.mem_univ Cx') hm'
        have hfx := hconst i Cx x hxCx Cx.nonempty.choose Cx.nonempty.choose_spec
        exact hx (by simp [hg_x, hfx])
      have hveq : v i = ∑ C : ι, c C • ψ C := by
        have h1 : v i = (FiniteBoundarySub Γ).mkQ g := by
          rw [← Quotient.out_eq (v i), eq_comm]
          change Submodule.Quotient.mk g = Submodule.Quotient.mk (f i)
          rw [Submodule.Quotient.eq, show g - f i = -((f i) - g) by abel]
          exact (FiniteBoundarySub Γ).neg_mem hdiff
        rw [h1]
        change (FiniteBoundarySub Γ).mkQ (∑ C : ι, c C • _) =
          ∑ C : ι, c C • (FiniteBoundarySub Γ).mkQ _
        simp only [map_sum, map_smul]
      rw [hveq]
      exact Submodule.sum_mem _ fun C _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨C, rfl⟩)
    let w : Fin (m + 1) → S := fun i ↦ ⟨v i, hv_mem i⟩
    have hw_ind : LinearIndependent (ZMod 2) w :=
      LinearIndependent.of_comp S.subtype hv_ind
    have hrank1 : ((m + 1 : ℕ) : Cardinal.{u}) ≤ Module.rank (ZMod 2) S :=
      Module.le_rank_iff.mpr ⟨w, hw_ind⟩
    have hrank2 : Module.rank (ZMod 2) S ≤ Cardinal.mk ι :=
      (rank_span_le (Set.range ψ)).trans Cardinal.mk_range_le
    rw [Cardinal.mk_fintype] at hrank2
    have hm_le : m + 1 ≤ Fintype.card ι := Nat.cast_le.mp (hrank1.trans hrank2)
    calc ((m + 1 : ℕ) : ℕ∞) ≤ (Fintype.card ι : ℕ∞) := Nat.cast_le.mpr hm_le
      _ = ENat.card ι := ENat.card_eq_coe_fintype_card.symm
      _ ≤ Γ.endCount := SimpleGraph.card_infinite_componentCompl_le_endCount Γ K

private lemma graph_endCount_eq_dimZ2 {V : Type u} (Γ : SimpleGraph V) [Γ.LocallyFinite]
    (hconn : Γ.Connected) : Γ.endCount = dimZ2 (FiniteBoundaryQuot Γ) :=
  enat_eq_of_forall_nat_le fun n ↦ match n with
    | 0 => by simp
    | m + 1 => nat_le_endCount_iff_dimZ2 Γ hconn m

private lemma mem_kFiniteSubmodule_of_inv_quot_finite {G : Type u} [Group G] {K : Subgroup G}
    (hComm : Subgroup.Commensurable.commensurator K = ⊤) {h : G → ZMod 2}
    (Q : Finset (G ⧸ K)) (hQ : ∀ g : G, h g ≠ 0 → ((g⁻¹ : G) : G ⧸ K) ∈ Q) :
    h ∈ kFiniteSubmodule G K := by
  classical
  have hcov := (commensurator_eq_top_iff_exists_finset_mul_subset K).mp hComm
  let F₀ : G ⧸ K → Finset G := fun q ↦ (hcov (Quotient.out q)⁻¹).choose
  refine (mem_kFiniteSubmodule_iff K h).mpr ⟨Q.biUnion F₀, fun x hx ↦ ?_⟩
  let q : G ⧸ K := ((x⁻¹ : G) : G ⧸ K)
  have hk₁ : x * Quotient.out q ∈ K := by
    have hmem : (Quotient.out q)⁻¹ * x⁻¹ ∈ K := QuotientGroup.eq.mp (Quotient.out_eq' q)
    rw [show x * Quotient.out q = ((Quotient.out q)⁻¹ * x⁻¹)⁻¹ by group]
    exact K.inv_mem hmem
  obtain ⟨s, hs, k', hk', hmul⟩ := (hcov (Quotient.out q)⁻¹).choose_spec (x * Quotient.out q) hk₁
  exact ⟨s, Finset.mem_biUnion.mpr ⟨q, hQ x hx, hs⟩, k', hk',
    by rw [show x = (x * Quotient.out q) * (Quotient.out q)⁻¹ by group, hmul]⟩

private lemma cosets_diff_finite {G : Type u} [Group G] {K : Subgroup G}
    (hComm : Subgroup.Commensurable.commensurator K = ⊤) {h : G → ZMod 2} (g₀ : G)
    (hh : leftMulRepresentation G g₀ h - h ∈ kFiniteSubmodule G K) :
    ∃ Q : Finset (G ⧸ K), ∀ x : G, h (x * g₀)⁻¹ ≠ h x⁻¹ → (x : G ⧸ K) ∈ Q := by
  classical
  have hcov := (commensurator_eq_top_iff_exists_finset_mul_subset K).mp hComm
  obtain ⟨F, hF⟩ := (mem_kFiniteSubmodule_iff K _).mp hh
  let E : G → Finset G := fun s ↦ (hcov s⁻¹).choose
  refine ⟨(F.biUnion E).image QuotientGroup.mk, fun x hx ↦ ?_⟩
  have hneq : (leftMulRepresentation G g₀ h - h) x⁻¹ ≠ 0 := by
    change h (g₀⁻¹ * x⁻¹) - h x⁻¹ ≠ 0
    rwa [show g₀⁻¹ * x⁻¹ = (x * g₀)⁻¹ by group, sub_ne_zero]
  obtain ⟨s, hs, k, hk, hxk⟩ := hF x⁻¹ hneq
  obtain ⟨u, hu, k', hk', hmul⟩ := (hcov s⁻¹).choose_spec k⁻¹ (K.inv_mem hk)
  refine Finset.mem_image.mpr ⟨u, Finset.mem_biUnion.mpr ⟨s, hs, hu⟩, ?_⟩
  rw [show x = k⁻¹ * s⁻¹ by rw [← inv_inv x, hxk]; group, hmul]
  exact (QuotientGroup.eq.mpr (by simpa using K.inv_mem hk')).symm

private def invCosetMap {G : Type u} [Group G] (K : Subgroup G) :
    (G ⧸ K → ZMod 2) →ₗ[ZMod 2] (G → ZMod 2) where
  toFun f g := f ((g⁻¹ : G) : G ⧸ K)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma invCosetMap_mem_kFinite_iff {G : Type u} [Group G] {K : Subgroup G}
    (hComm : Subgroup.Commensurable.commensurator K = ⊤) (f : G ⧸ K → ZMod 2) :
    invCosetMap K f ∈ kFiniteSubmodule G K ↔ (Function.support f).Finite := by
  classical
  constructor
  · intro hf
    have hcov := (commensurator_eq_top_iff_exists_finset_mul_subset K).mp hComm
    obtain ⟨F, hF⟩ := (mem_kFiniteSubmodule_iff K _).mp hf
    let E : G → Finset G := fun s ↦ (hcov s⁻¹).choose
    refine ((F.biUnion E).image QuotientGroup.mk).finite_toSet.subset fun q hq ↦ ?_
    let g := Quotient.out q
    have hgq : (g : G ⧸ K) = q := Quotient.out_eq' q
    have hnz : invCosetMap K f g⁻¹ ≠ 0 := by
      change f (((g⁻¹)⁻¹ : G) : G ⧸ K) ≠ 0; rwa [inv_inv, hgq]
    obtain ⟨s, hs, k, hk, hgk⟩ := hF g⁻¹ hnz
    obtain ⟨u, hu, k', hk', hmul⟩ := (hcov s⁻¹).choose_spec k⁻¹ (K.inv_mem hk)
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u, Finset.mem_biUnion.mpr ⟨s, hs, hu⟩, ?_⟩)
    rw [← hgq, show g = k⁻¹ * s⁻¹ by rw [← inv_inv g, hgk]; group, hmul]
    exact (QuotientGroup.eq.mpr (by simpa using K.inv_mem hk')).symm
  · intro hf
    exact mem_kFiniteSubmodule_of_inv_quot_finite hComm hf.toFinset fun g hg ↦
      hf.mem_toFinset.mpr hg

private lemma invCosetMap_mem_invariants {G : Type u} [Group G] {S : Set G} {K : Subgroup G}
    (hComm : Subgroup.Commensurable.commensurator K = ⊤) (hGen : Subgroup.closure S = ⊤)
    {f : G ⧸ K → ZMod 2} (hf : f ∈ almostInvSubmodule (connerMihalikGraph S K)) :
    (Submodule.Quotient.mk (invCosetMap K f) : (G → ZMod 2) ⧸ kFiniteSubmodule G K) ∈
      (quotKFiniteRepresentation G K).invariants := by
  rw [Representation.mem_invariants]
  let Hstab : Subgroup G :=
    { carrier := { g : G |
        quotKFiniteRepresentation G K g (Submodule.Quotient.mk (invCosetMap K f)) =
          Submodule.Quotient.mk (invCosetMap K f) }
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        change quotKFiniteRepresentation G K (a * b) _ = _
        rw [map_mul, mul_apply_eq_comp, hb, ha]
      inv_mem' := fun {a} ha ↦ by
        change quotKFiniteRepresentation G K a⁻¹ _ = _
        have h1 := congrArg (quotKFiniteRepresentation G K a⁻¹) ha
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h1
        exact h1.symm }
  have hS_sub : S ⊆ Hstab := fun s hs ↦ by
    change Submodule.Quotient.mk (leftMulRepresentation G s (invCosetMap K f)) =
      Submodule.Quotient.mk (invCosetMap K f)
    rw [Submodule.Quotient.eq]
    refine mem_kFiniteSubmodule_of_inv_quot_finite hComm
      (hf.image (fun d : (connerMihalikGraph S K).Dart ↦ d.fst)).toFinset
      fun g hg ↦ ?_
    change f (((s⁻¹ * g)⁻¹ : G) : G ⧸ K) - f ((g⁻¹ : G) : G ⧸ K) ≠ 0 at hg
    rw [show (s⁻¹ * g)⁻¹ = g⁻¹ * s by group, sub_ne_zero] at hg
    have hqne : ((g⁻¹ : G) : G ⧸ K) ≠ ((g⁻¹ * s : G) : G ⧸ K) := fun h ↦ hg (congrArg f h.symm)
    have hadj : (connerMihalikGraph S K).Adj ((g⁻¹ : G) : G ⧸ K) ((g⁻¹ * s : G) : G ⧸ K) :=
      (connerMihalikGraph_adj S K).mpr ⟨hqne, s, hs, Or.inl ⟨g⁻¹, g⁻¹ * s, rfl, rfl,
        nonempty_smul_mul_singleton_inter_iff.mpr ⟨1, K.one_mem, by simp⟩⟩⟩
    exact (hf.image (fun d : (connerMihalikGraph S K).Dart ↦ d.fst)).mem_toFinset.mpr
      ⟨⟨(((g⁻¹ : G) : G ⧸ K), ((g⁻¹ * s : G) : G ⧸ K)), hadj⟩, hg.symm, rfl⟩
  have htop : Hstab = ⊤ := by rw [eq_top_iff, ← hGen, Subgroup.closure_le]; exact hS_sub
  intro g; exact (htop ▸ Subgroup.mem_top g : g ∈ Hstab)

private lemma invCosetMap_surjective {G : Type u} [Group G] {S : Set G} {K : Subgroup G}
    (hComm : Subgroup.Commensurable.commensurator K = ⊤) (hFin : S.Finite) (hSymm : S⁻¹ ⊆ S)
    (hTK : ∃ T : Finset G, (T : Set G) ⊆ S ∧ Subgroup.closure (T : Set G) = K)
    {h : G → ZMod 2}
    (hu : (Submodule.Quotient.mk h : (G → ZMod 2) ⧸ kFiniteSubmodule G K) ∈
      (quotKFiniteRepresentation G K).invariants) :
    ∃ f ∈ almostInvSubmodule (connerMihalikGraph S K),
      (Submodule.Quotient.mk (invCosetMap K f) : (G → ZMod 2) ⧸ kFiniteSubmodule G K) =
        Submodule.Quotient.mk h := by
  classical
  have : (connerMihalikGraph S K).LocallyFinite := connerMihalikGraph_locallyFinite hComm hFin
  rw [Representation.mem_invariants] at hu
  have hdiff : ∀ g : G, leftMulRepresentation G g h - h ∈ kFiniteSubmodule G K := fun g ↦
    (Submodule.Quotient.eq (p := kFiniteSubmodule G K)).mp (hu g)
  obtain ⟨T, -, hTgen⟩ := hTK
  let Q_pos : G → Finset (G ⧸ K) := fun g ↦ (cosets_diff_finite hComm g (hdiff g)).choose
  let Q_neg : G → Finset (G ⧸ K) := fun g ↦ (cosets_diff_finite hComm g⁻¹ (hdiff g⁻¹)).choose
  let Q₀ : Finset (G ⧸ K) := T.biUnion Q_pos ∪ T.biUnion Q_neg
  have hK_const : ∀ x : G, (x : G ⧸ K) ∉ Q₀ → ∀ k ∈ K, h (x * k)⁻¹ = h x⁻¹ := by
    intro x hxQ k hk
    rw [← hTgen] at hk
    refine Subgroup.closure_induction_right (p := fun (k : G) _ ↦ h (x * k)⁻¹ = h x⁻¹)
      (by simp) ?_ ?_ hk
    · intro k hk' t ht ih
      have hcos : ((x * k : G) : G ⧸ K) = (x : G ⧸ K) := by
        change Quotient.mk _ (x * k) = Quotient.mk _ x
        rw [QuotientGroup.eq, show (x * k)⁻¹ * x = k⁻¹ by group]
        exact K.inv_mem (hTgen ▸ hk')
      have hnot : ((x * k : G) : G ⧸ K) ∉ Q_pos t := fun hmem ↦
        hxQ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, ht, hcos ▸ hmem⟩))
      have heq := not_not.mp fun hne ↦ hnot
        ((cosets_diff_finite hComm t (hdiff t)).choose_spec (x * k) hne)
      rw [← mul_assoc, heq, ih]
    · intro k hk' t ht ih
      have hcos : ((x * k : G) : G ⧸ K) = (x : G ⧸ K) := by
        change Quotient.mk _ (x * k) = Quotient.mk _ x
        rw [QuotientGroup.eq, show (x * k)⁻¹ * x = k⁻¹ by group]
        exact K.inv_mem (hTgen ▸ hk')
      have hnot : ((x * k : G) : G ⧸ K) ∉ Q_neg t := fun hmem ↦
        hxQ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, ht, hcos ▸ hmem⟩))
      have heq := not_not.mp fun hne ↦ hnot
        ((cosets_diff_finite hComm t⁻¹ (hdiff t⁻¹)).choose_spec (x * k) hne)
      rw [← mul_assoc, heq, ih]
  let f : G ⧸ K → ZMod 2 := fun q ↦ h (Quotient.out q)⁻¹
  refine ⟨f, ?_, ?_⟩
  · let R : G → Finset (G ⧸ K) := fun s ↦ (cosets_diff_finite hComm s (hdiff s)).choose
    have hD_fin := finite_dart_fst_mem (connerMihalikGraph S K)
      (Q₀.finite_toSet.union (hFin.biUnion fun s _ ↦ (R s).finite_toSet))
    refine (hD_fin.union (hD_fin.image SimpleGraph.Dart.symm)).subset fun d hd ↦ ?_
    change f d.fst ≠ f d.snd at hd
    by_cases h1 : d.fst ∈ Q₀
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : d.snd ∈ Q₀
      · exact Or.inr ⟨d.symm, Or.inl h2, d.symm_symm⟩
      · refine Or.inl (Or.inr ?_)
        let g₁ := Quotient.out d.fst
        let g₂ := Quotient.out d.snd
        have hg₁ : (g₁ : G ⧸ K) = d.fst := Quotient.out_eq' d.fst
        have hg₂ : (g₂ : G ⧸ K) = d.snd := Quotient.out_eq' d.snd
        have hadj : (connerMihalikGraph S K).Adj (g₁ : G ⧸ K) (g₂ : G ⧸ K) := by
          rw [hg₁, hg₂]; exact d.adj
        obtain ⟨_, s, hs, k, hk, hmk⟩ := (connerMihalikGraph_adj_mk_iff_exists_mul hSymm K).mp hadj
        have hk' : (g₁ * k * s)⁻¹ * g₂ ∈ K := QuotientGroup.eq.mp hmk
        have hf1 : f d.fst = h (g₁ * k)⁻¹ := (hK_const g₁ (hg₁ ▸ h1) k hk).symm
        have hf2 : f d.snd = h (g₁ * k * s)⁻¹ := by
          change h g₂⁻¹ = _
          rw [show g₂ = g₁ * k * s * ((g₁ * k * s)⁻¹ * g₂) by group]
          exact hK_const (g₁ * k * s) (by rwa [hmk, hg₂]) _ hk'
        have hne : h (g₁ * k * s)⁻¹ ≠ h (g₁ * k)⁻¹ := by rw [← hf2, ← hf1]; exact hd.symm
        have hmemR := (cosets_diff_finite hComm s (hdiff s)).choose_spec (g₁ * k) hne
        have hcos1 : ((g₁ * k : G) : G ⧸ K) = d.fst := by
          rw [← hg₁]; exact QuotientGroup.eq.mpr (by simpa using hk)
        exact Set.mem_biUnion hs (hcos1 ▸ hmemR)
  · rw [Submodule.Quotient.eq]
    refine mem_kFiniteSubmodule_of_inv_quot_finite hComm Q₀ fun g hg ↦ ?_
    change f ((g⁻¹ : G) : G ⧸ K) - h g ≠ 0 at hg
    rw [sub_ne_zero] at hg
    by_contra hnot
    let x := g⁻¹
    have hk : x⁻¹ * Quotient.out (x : G ⧸ K) ∈ K :=
      QuotientGroup.eq.mp (Quotient.out_eq' (x : G ⧸ K)).symm
    have hconst := hK_const x hnot _ hk
    rw [show x * (x⁻¹ * Quotient.out (x : G ⧸ K)) = Quotient.out (x : G ⧸ K) by group] at hconst
    change h (Quotient.out (x : G ⧸ K))⁻¹ = h (g⁻¹)⁻¹ at hconst
    rw [inv_inv] at hconst
    exact hg hconst

private theorem connerMihalikGraph_endCount_eq_tildeEndCount_of_symm {G : Type u} [Group G]
    {S : Set G} {K : Subgroup G}
    (hComm : Subgroup.Commensurable.commensurator K = ⊤)
    (hFin : S.Finite) (hSymm : S⁻¹ ⊆ S) (hGen : Subgroup.closure S = ⊤)
    (hTK : ∃ T : Finset G, (T : Set G) ⊆ S ∧ Subgroup.closure (T : Set G) = K) :
    (connerMihalikGraph S K).endCount = tildeEndCount G K := by
  let Γ := connerMihalikGraph S K
  have : Γ.LocallyFinite := connerMihalikGraph_locallyFinite hComm hFin
  rw [graph_endCount_eq_dimZ2 Γ (connerMihalikGraph_connected hGen), tildeEndCount_def]
  let ψ₀ : almostInvSubmodule Γ →ₗ[ZMod 2] (quotKFiniteRepresentation G K).invariants :=
    { toFun := fun f ↦ ⟨Submodule.Quotient.mk (invCosetMap K f.1),
        invCosetMap_mem_invariants hComm hGen f.2⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext (by
        change (Submodule.Quotient.mk (invCosetMap K (f₁.1 + f₂.1)) :
            (G → ZMod 2) ⧸ kFiniteSubmodule G K) =
          Submodule.Quotient.mk (invCosetMap K f₁.1) +
            Submodule.Quotient.mk (invCosetMap K f₂.1)
        rw [map_add, Submodule.Quotient.mk_add])
      map_smul' := fun a f ↦ Subtype.ext (by
        change (Submodule.Quotient.mk (invCosetMap K (a • f.1)) :
            (G → ZMod 2) ⧸ kFiniteSubmodule G K) =
          a • Submodule.Quotient.mk (invCosetMap K f.1)
        rw [map_smul, Submodule.Quotient.mk_smul]) }
  have hker : LinearMap.ker ψ₀ = FiniteBoundarySub Γ := by
    ext f
    simp only [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero,
      Submodule.mem_comap, Submodule.coe_subtype, ψ₀]
    change (Submodule.Quotient.mk (invCosetMap K f.1) :
        (G → ZMod 2) ⧸ kFiniteSubmodule G K) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    exact invCosetMap_mem_kFinite_iff hComm f.1
  let ψ : FiniteBoundaryQuot Γ →ₗ[ZMod 2] (quotKFiniteRepresentation G K).invariants :=
    Submodule.liftQ (FiniteBoundarySub Γ) ψ₀ (le_of_eq hker.symm)
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot]; exact Submodule.ker_liftQ_eq_bot _ _ _ (le_of_eq hker)
  have hsurj : Function.Surjective ψ := by
    rintro ⟨u, hu⟩
    obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective (p := kFiniteSubmodule G K) u
    obtain ⟨f, hf, hfeq⟩ := invCosetMap_surjective hComm hFin hSymm hTK hu
    exact ⟨Submodule.Quotient.mk ⟨f, hf⟩, Subtype.ext (by simpa [ψ, ψ₀] using hfeq)⟩
  exact dimZ2_congr (LinearEquiv.ofBijective ψ ⟨hinj, hsurj⟩)

/-- **Proposition 3.1 (2)** (Conner--Mihalik, Theorem 5.4): if $K$ is commensurated in $G$,
$S$ is a finite generating set of $G$, and $K$ is generated by a finite subset of $S$,
then `(connerMihalikGraph S K).endCount = tildeEndCount G K`. -/
theorem connerMihalikGraph_endCount_eq_tildeEndCount {G : Type u} [Group G]
    {S : Set G} {K : Subgroup G}
    (hComm : Subgroup.Commensurable.commensurator K = ⊤)
    (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    (hTK : ∃ T : Finset G, (T : Set G) ⊆ S ∧ Subgroup.closure (T : Set G) = K) :
    (connerMihalikGraph S K).endCount = tildeEndCount G K := by
  have hSymm' : (S ∪ S⁻¹)⁻¹ ⊆ S ∪ S⁻¹ := by
    intro x hx
    rw [Set.mem_inv, Set.mem_union, Set.mem_inv] at hx
    rcases hx with h | h
    · exact Or.inr (Set.mem_inv.mpr h)
    · exact Or.inl (inv_inv x ▸ h)
  have hGen' : Subgroup.closure (S ∪ S⁻¹) = ⊤ :=
    eq_top_iff.mpr (hGen ▸ Subgroup.closure_mono Set.subset_union_left)
  obtain ⟨T, hT, hTgen⟩ := hTK
  rw [← connerMihalikGraph_union_inv S K]
  exact connerMihalikGraph_endCount_eq_tildeEndCount_of_symm hComm (hFin.union hFin.inv) hSymm'
    hGen' ⟨T, hT.trans Set.subset_union_left, hTgen⟩

theorem connerMihalikGraph_endCount_eq_tildeEndCount_of_le {G : Type u} [Group G]
    {S : Set G} {K : Subgroup G}
    (hComm : Subgroup.Commensurable.commensurator K = ⊤)
    (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    (hK : K ≤ Subgroup.closure (S ∩ (K : Set G))) :
    (connerMihalikGraph S K).endCount = tildeEndCount G K := by
  have hSK_fin : (S ∩ (K : Set G)).Finite := hFin.inter_of_left _
  refine connerMihalikGraph_endCount_eq_tildeEndCount hComm hFin hGen
    ⟨hSK_fin.toFinset, fun _ hx ↦ (hSK_fin.mem_toFinset.mp hx).1, le_antisymm ?_ ?_⟩
  · rw [Subgroup.closure_le]; intro x hx; exact (hSK_fin.mem_toFinset.mp hx).2
  · simpa [hSK_fin.coe_toFinset] using hK

theorem connerMihalikGraph_isOneEnded {G : Type*} [Group G]
    {S : Set G} {K : Subgroup G}
    (hComm : Subgroup.Commensurable.commensurator K = ⊤)
    (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    (hTK : ∃ T : Finset G, (T : Set G) ⊆ S ∧ Subgroup.closure (T : Set G) = K)
    (hEnd : tildeEndCount G K = 1) :
    (connerMihalikGraph S K).IsOneEnded := by
  have _ : (connerMihalikGraph S K).LocallyFinite := connerMihalikGraph_locallyFinite hComm hFin
  have _ : Fact (connerMihalikGraph S K).Preconnected :=
    ⟨(connerMihalikGraph_connected hGen).preconnected⟩
  rw [← SimpleGraph.endCount_eq_one_iff_isOneEnded]
  exact (connerMihalikGraph_endCount_eq_tildeEndCount hComm hFin hGen hTK).trans hEnd

theorem infinite_quotient_of_isOneEnded {G : Type*} [Group G] {S : Set G} {K : Subgroup G}
    (hLF : (connerMihalikGraph S K).LocallyFinite)
    (hconn : (connerMihalikGraph S K).Connected)
    (h1 : (connerMihalikGraph S K).IsOneEnded) :
    Infinite (G ⧸ K) := by
  have _ : Fact (connerMihalikGraph S K).Preconnected := ⟨hconn.preconnected⟩
  by_contra hnot
  have _ : Finite (G ⧸ K) := not_infinite_iff_finite.mp hnot
  have h0 := SimpleGraph.endCount_eq_zero_of_finite (connerMihalikGraph S K)
  have hone := (SimpleGraph.endCount_eq_one_iff_isOneEnded (connerMihalikGraph S K)).mpr h1
  rw [h0] at hone; exact absurd hone (by decide)

end EndCountEquality

/-! ### 4. Escape Radius $N(r)$ (Definition 3.2) -/

section EscapeRadius

variable {G : Type*} [Group G]

/-- Vertices of `G ⧸ K` not belonging to any infinite connected component of
$\Lambda(S, K, G) \setminus B(r, K)$. When $\Lambda(S, K, G)$ is locally finite, connected, and
one-ended, this equals the complement of the unique unbounded component. -/
def nonUnboundedSet (S : Set G) (K : Subgroup G) (r : ℕ) : Set (G ⧸ K) :=
  { q : G ⧸ K | ¬ ∃ C : (connerMihalikGraph S K).ComponentCompl
      (cosetBall S K r ((1 : G) : G ⧸ K)),
      q ∈ C ∧ (C : Set (G ⧸ K)).Infinite }

lemma nonUnboundedSet_def (S : Set G) (K : Subgroup G) (r : ℕ) :
    nonUnboundedSet S K r =
      { q : G ⧸ K | ¬ ∃ C : (connerMihalikGraph S K).ComponentCompl
        (cosetBall S K r ((1 : G) : G ⧸ K)),
        q ∈ C ∧ (C : Set (G ⧸ K)).Infinite } := by rfl

@[simp] lemma mem_nonUnboundedSet_iff {S : Set G} {K : Subgroup G} {r : ℕ} {q : G ⧸ K} :
    q ∈ nonUnboundedSet S K r ↔
      ¬ ∃ C : (connerMihalikGraph S K).ComponentCompl
        (cosetBall S K r ((1 : G) : G ⧸ K)),
        q ∈ C ∧ (C : Set (G ⧸ K)).Infinite := Iff.rfl

/-- **Definition 3.2**: `escapeRadius S K r` is
$N(r) := \sup \{ |q| : q \notin U_r \}$, where $U_r$ is the unique unbounded component of
$\Lambda(S, K, G) \setminus B(r, K)$. -/
noncomputable def escapeRadius (S : Set G) (K : Subgroup G) (r : ℕ) : ℕ :=
  sSup (cosetNorm S K '' nonUnboundedSet S K r)

lemma escapeRadius_def (S : Set G) (K : Subgroup G) (r : ℕ) :
    escapeRadius S K r = sSup (cosetNorm S K '' nonUnboundedSet S K r) := by rfl

private lemma unique_infinite_component_of_finset {V : Type*} (Γ : SimpleGraph V)
    [Γ.LocallyFinite] (hconn : Γ.Connected) (h1 : Γ.IsOneEnded) (Bf : Finset V) :
    ∃! C₀ : Γ.ComponentCompl (Bf : Set V), (C₀ : Set V).Infinite := by
  have hpre : Fact Γ.Preconnected := ⟨hconn.preconnected⟩
  let ω₀ : Γ.GraphEnd := (Classical.choice h1).default
  refine ⟨ω₀.endComponent Bf.finite_toSet, ?_, fun C hC_inf ↦ ?_⟩
  · have h := SimpleGraph.«end».component_infinite ω₀.toEnd Bf
    simpa only [SimpleGraph.GraphEnd.toEnd_component] using h
  · obtain ⟨d, hd⟩ := SimpleGraph.eval_end_surjective_infinite_componentCompl Γ Bf ⟨C, hC_inf⟩
    have hd_eq : d = ω₀.toEnd := by
      rw [← Γ.toEnd_graphEndEquivEnd_symm d]
      exact congrArg SimpleGraph.GraphEnd.toEnd ((Classical.choice h1).uniq _)
    have hcomp := congrArg Subtype.val hd
    rw [hd_eq, SimpleGraph.endEval_coe, SimpleGraph.GraphEnd.toEnd_component] at hcomp
    exact hcomp.symm

private lemma unique_infinite_component_outside_ball {S : Set G} {K : Subgroup G}
    (hLF : (connerMihalikGraph S K).LocallyFinite)
    (hconn : (connerMihalikGraph S K).Connected)
    (h1 : (connerMihalikGraph S K).IsOneEnded) (r : ℕ) :
    ∃! C₀ : (connerMihalikGraph S K).ComponentCompl (cosetBall S K r ((1 : G) : G ⧸ K)),
      (C₀ : Set (G ⧸ K)).Infinite := by
  have hB_fin : (cosetBall S K r ((1 : G) : G ⧸ K)).Finite :=
    finite_cosetBall hLF r ((1 : G) : G ⧸ K)
  have h := unique_infinite_component_of_finset (connerMihalikGraph S K) hconn h1 hB_fin.toFinset
  rwa [hB_fin.coe_toFinset] at h

theorem finite_nonUnboundedSet_of_isOneEnded {S : Set G} {K : Subgroup G}
    (hLF : (connerMihalikGraph S K).LocallyFinite)
    (hconn : (connerMihalikGraph S K).Connected)
    (h1 : (connerMihalikGraph S K).IsOneEnded) (r : ℕ) :
    (nonUnboundedSet S K r).Finite := by
  let Γ := connerMihalikGraph S K
  let B := cosetBall S K r ((1 : G) : G ⧸ K)
  have hB_fin : B.Finite := finite_cosetBall hLF r ((1 : G) : G ⧸ K)
  have hBf_coe : (hB_fin.toFinset : Set (G ⧸ K)) = B := hB_fin.coe_toFinset
  have hpre : Fact Γ.Preconnected := ⟨hconn.preconnected⟩
  obtain ⟨C₀, hC₀_inf, hC₀_uniq⟩ := unique_infinite_component_outside_ball hLF hconn h1 r
  have : Finite (Γ.ComponentCompl B) := by
    have hfin := Γ.componentCompl_finite hB_fin.toFinset
    rwa [hBf_coe] at hfin
  have hsub : nonUnboundedSet S K r ⊆
      B ∪ ⋃ C ∈ { C : Γ.ComponentCompl B | C ≠ C₀ }, (C : Set (G ⧸ K)) := fun q hq ↦ by
    by_cases hqB : q ∈ B
    · exact Or.inl hqB
    · refine Or.inr (Set.mem_biUnion ?_ (Γ.componentComplMk_mem hqB))
      exact fun heq ↦ hq ⟨Γ.componentComplMk hqB, Γ.componentComplMk_mem hqB, heq ▸ hC₀_inf⟩
  exact (hB_fin.union ((Set.toFinite _).biUnion fun C (hne : C ≠ C₀) ↦
    by_contra fun hinf ↦ hne (hC₀_uniq C hinf))).subset hsub

theorem finite_nonUnboundedSet {S : Set G} {K : Subgroup G}
    (hComm : Subgroup.Commensurable.commensurator K = ⊤)
    (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    (hTK : ∃ T : Finset G, (T : Set G) ⊆ S ∧ Subgroup.closure (T : Set G) = K)
    (hEnd : tildeEndCount G K = 1) (r : ℕ) :
    (nonUnboundedSet S K r).Finite :=
  finite_nonUnboundedSet_of_isOneEnded (connerMihalikGraph_locallyFinite hComm hFin)
    (connerMihalikGraph_connected hGen)
    (connerMihalikGraph_isOneEnded hComm hFin hGen hTK hEnd) r

theorem bddAbove_cosetNorm_nonUnboundedSet {S : Set G} {K : Subgroup G}
    (hLF : (connerMihalikGraph S K).LocallyFinite)
    (hconn : (connerMihalikGraph S K).Connected)
    (h1 : (connerMihalikGraph S K).IsOneEnded) (r : ℕ) :
    BddAbove (cosetNorm S K '' nonUnboundedSet S K r) :=
  ((finite_nonUnboundedSet_of_isOneEnded hLF hconn h1 r).image (cosetNorm S K)).bddAbove

theorem cosetNorm_le_escapeRadius {S : Set G} {K : Subgroup G}
    (hLF : (connerMihalikGraph S K).LocallyFinite)
    (hconn : (connerMihalikGraph S K).Connected)
    (h1 : (connerMihalikGraph S K).IsOneEnded) (r : ℕ) {q : G ⧸ K}
    (hq : q ∈ nonUnboundedSet S K r) :
    cosetNorm S K q ≤ escapeRadius S K r :=
  le_csSup (bddAbove_cosetNorm_nonUnboundedSet hLF hconn h1 r) ⟨q, hq, rfl⟩

theorem escapeRadius_spec_of_isOneEnded {S : Set G} {K : Subgroup G}
    (hLF : (connerMihalikGraph S K).LocallyFinite)
    (hconn : (connerMihalikGraph S K).Connected)
    (h1 : (connerMihalikGraph S K).IsOneEnded) (r : ℕ) {q₁ q₂ : G ⧸ K}
    (hq₁ : escapeRadius S K r < cosetNorm S K q₁)
    (hq₂ : escapeRadius S K r < cosetNorm S K q₂) :
    ∃ p : (connerMihalikGraph S K).Walk q₁ q₂, ∀ x ∈ p.support, r < cosetNorm S K x := by
  obtain ⟨C₀, _, hC₀_uniq⟩ := unique_infinite_component_outside_ball hLF hconn h1 r
  have hmem : ∀ {q : G ⧸ K}, escapeRadius S K r < cosetNorm S K q → q ∈ C₀ := fun {q} hq ↦ by
    have hnot : q ∉ nonUnboundedSet S K r :=
      fun hmem ↦ not_le_of_gt hq (cosetNorm_le_escapeRadius hLF hconn h1 r hmem)
    rw [mem_nonUnboundedSet_iff, not_not] at hnot
    obtain ⟨C, hqC, hCinf⟩ := hnot
    rwa [← hC₀_uniq C hCinf]
  obtain ⟨p, hp⟩ := SimpleGraph.ComponentCompl.exists_walk_mem (hmem hq₁) (hmem hq₂)
  refine ⟨p, fun x hx ↦ ?_⟩
  have hxB : x ∉ cosetBall S K r ((1 : G) : G ⧸ K) := C₀.notMem_of_mem (hp x hx)
  rwa [mem_cosetBall_one_iff hconn, not_le] at hxB

/-- Key connectivity property of Definition 3.2: any two cosets of norm
strictly greater than $N(r)$ are joined by a path in $\Lambda(S, K, G)$ staying strictly outside
$B(r, K)$. -/
theorem escapeRadius_spec {S : Set G} {K : Subgroup G}
    (hComm : Subgroup.Commensurable.commensurator K = ⊤)
    (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    (hTK : ∃ T : Finset G, (T : Set G) ⊆ S ∧ Subgroup.closure (T : Set G) = K)
    (hEnd : tildeEndCount G K = 1) (r : ℕ) {q₁ q₂ : G ⧸ K}
    (hq₁ : escapeRadius S K r < cosetNorm S K q₁)
    (hq₂ : escapeRadius S K r < cosetNorm S K q₂) :
    ∃ p : (connerMihalikGraph S K).Walk q₁ q₂, ∀ x ∈ p.support, r < cosetNorm S K x :=
  escapeRadius_spec_of_isOneEnded (connerMihalikGraph_locallyFinite hComm hFin)
    (connerMihalikGraph_connected hGen)
    (connerMihalikGraph_isOneEnded hComm hFin hGen hTK hEnd) r hq₁ hq₂

end EscapeRadius

/-! ### 5. Geodesic Segments, Bi-Infinite Geodesics, and Neighborhoods (Lemmas 3.3--3.5) -/

section GeodesicLemmas

variable {G : Type*} [Group G]

private lemma walk_dist_getVert_eq {V : Type*} (Γ : SimpleGraph V) (hconn : Γ.Connected)
    {u v : V} {p : Γ.Walk u v} (hp : p.length = Γ.dist u v)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    Γ.dist (p.getVert i) (p.getVert j) = j - i := by
  have hsub_le : ∀ {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length),
      Γ.dist (p.getVert a) (p.getVert b) ≤ b - a := fun hab _ ↦ by
    let q : Γ.Walk (p.getVert _) (p.getVert _) :=
      ((p.drop _).take (_ - _)).copy rfl
        (by rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_of_le hab])
    refine (SimpleGraph.dist_le q).trans ?_
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length,
      SimpleGraph.Walk.drop_length]
    exact min_le_left _ _
  have h1 := hsub_le (Nat.zero_le i) (hij.trans hj)
  have h2 := hsub_le hij hj
  have h3 := hsub_le hj le_rfl
  rw [SimpleGraph.Walk.getVert_zero] at h1; rw [SimpleGraph.Walk.getVert_length] at h3
  have htri1 := hconn.dist_triangle (u := u) (v := p.getVert i) (w := p.getVert j)
  have htri2 := hconn.dist_triangle (u := u) (v := p.getVert j) (w := v)
  omega

/-- **Lemma 3.3**: For any `g : G`, there exists a geodesic segment
`γ : Fin (|gK| + 1) → G ⧸ K` from `K` to `gK`. -/
theorem exists_geodesic_segment {S : Set G} {K : Subgroup G}
    (hGen : Subgroup.closure S = ⊤) (g : G) :
    ∃ γ : Fin (cosetNorm S K (g : G ⧸ K) + 1) → G ⧸ K,
      γ 0 = ((1 : G) : G ⧸ K) ∧
      γ (Fin.last (cosetNorm S K (g : G ⧸ K))) = (g : G ⧸ K) ∧
      (∀ i j : Fin (cosetNorm S K (g : G ⧸ K) + 1),
        (connerMihalikGraph S K).dist (γ i) (γ j) = Nat.dist i.1 j.1) ∧
      (∀ i : Fin (cosetNorm S K (g : G ⧸ K)),
        (connerMihalikGraph S K).Adj (γ i.castSucc) (γ i.succ)) := by
  have hconn := connerMihalikGraph_connected (K := K) hGen
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist ((1 : G) : G ⧸ K) (g : G ⧸ K)
  let γ : Fin (cosetNorm S K (g : G ⧸ K) + 1) → G ⧸ K := fun i ↦ p.getVert i.1
  have hdist : ∀ i j : Fin (cosetNorm S K (g : G ⧸ K) + 1),
      (connerMihalikGraph S K).dist (γ i) (γ j) = Nat.dist i.1 j.1 := fun i j ↦ by
    have hle_p : ∀ k : Fin (cosetNorm S K (g : G ⧸ K) + 1), k.1 ≤ p.length := fun k ↦ by
      rw [hp, ← cosetNorm_def]; exact Nat.le_of_lt_succ k.isLt
    rcases le_total i.1 j.1 with hij | hji
    · rw [Nat.dist_eq_sub_of_le hij]
      exact walk_dist_getVert_eq (connerMihalikGraph S K) hconn hp hij (hle_p j)
    · rw [SimpleGraph.dist_comm, Nat.dist_comm, Nat.dist_eq_sub_of_le hji]
      exact walk_dist_getVert_eq (connerMihalikGraph S K) hconn hp hji (hle_p i)
  refine ⟨γ, p.getVert_zero, ?_, hdist, fun i ↦ ?_⟩
  · change p.getVert (cosetNorm S K (g : G ⧸ K)) = (g : G ⧸ K)
    rw [cosetNorm_def, ← hp]; exact p.getVert_length
  · rw [← SimpleGraph.dist_eq_one_iff_adj, hdist i.castSucc i.succ]
    change Nat.dist i.1 (i.1 + 1) = 1
    rw [Nat.dist_eq_sub_of_le (Nat.le_succ _)]
    omega

theorem exists_cosetNorm_eq {S : Set G} {K : Subgroup G}
    (hLF : (connerMihalikGraph S K).LocallyFinite)
    (hconn : (connerMihalikGraph S K).Connected)
    [Infinite (G ⧸ K)] (n : ℕ) :
    ∃ q : G ⧸ K, cosetNorm S K q = n := by
  have hfin := finite_cosetBall hLF n ((1 : G) : G ⧸ K)
  obtain ⟨q, hq⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  have hlt : n < cosetNorm S K q := by
    have hnot : q ∉ cosetBall S K n ((1 : G) : G ⧸ K) := hq.2
    rw [mem_cosetBall_one_iff hconn] at hnot
    exact not_le.mp hnot
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist ((1 : G) : G ⧸ K) q
  refine ⟨p.getVert n, ?_⟩
  have h := walk_dist_getVert_eq (connerMihalikGraph S K) hconn hp (Nat.zero_le n)
    (by rw [hp, ← cosetNorm_def]; exact hlt.le)
  simpa [cosetNorm_def, p.getVert_zero] using h

theorem le_escapeRadius {S : Set G} {K : Subgroup G}
    (hLF : (connerMihalikGraph S K).LocallyFinite)
    (hconn : (connerMihalikGraph S K).Connected)
    (h1 : (connerMihalikGraph S K).IsOneEnded) (r : ℕ) :
    r ≤ escapeRadius S K r := by
  have _ : Infinite (G ⧸ K) := infinite_quotient_of_isOneEnded hLF hconn h1
  obtain ⟨q, hq⟩ := exists_cosetNorm_eq hLF hconn r
  have hq_non : q ∈ nonUnboundedSet S K r := fun ⟨C, hqC, _⟩ ↦
    C.notMem_of_mem hqC ((mem_cosetBall_one_iff hconn).mpr hq.le)
  exact hq ▸ cosetNorm_le_escapeRadius hLF hconn h1 r hq_non

private lemma exists_pointwise_limit_of_finite_fibers {α : Type*} (f : ℕ → ℤ → α)
    (hfin : ∀ n : ℤ, (Set.range fun r ↦ f r n).Finite) :
    ∃ γ : ℤ → α, ∀ (S : Finset ℤ) (R : ℕ), ∃ r ≥ R, ∀ n ∈ S, f r n = γ n := by
  classical
  let idx : ℕ → ℤ := fun k ↦ if k % 2 = 0 then (k / 2 : ℕ) else -((k / 2 + 1 : ℕ) : ℤ)
  have hidx_surj : Function.Surjective idx := fun z ↦ by
    rcases le_or_gt 0 z with hz | hz
    · refine ⟨2 * z.toNat, ?_⟩; dsimp only [idx]; split_ifs with h <;> omega
    · refine ⟨2 * (-z - 1).toNat + 1, ?_⟩; dsimp only [idx]; split_ifs with h <;> omega
  have hstep : ∀ (I : Set ℕ) (_ : I.Infinite) (n : ℤ),
      ∃ y : α, { r ∈ I | f r n = y }.Infinite := fun I hI n ↦ by
    by_contra hnone; push Not at hnone
    have hcov : I ⊆ ⋃ y ∈ Set.range (fun r ↦ f r n), { r ∈ I | f r n = y } :=
      fun r hr ↦ Set.mem_biUnion ⟨r, rfl⟩ ⟨hr, rfl⟩
    exact hI (((hfin n).biUnion fun y hy ↦ hnone y).subset hcov)
  let seq : ℕ → Σ I : Set ℕ, α ×' I.Infinite :=
    Nat.rec ⟨Set.univ, ⟨f 0 0, Set.infinite_univ⟩⟩ fun k ⟨I, _, hI⟩ ↦
      let h := hstep I hI (idx k)
      ⟨{ r ∈ I | f r (idx k) = h.choose }, h.choose, h.choose_spec⟩
  have hI_sub : ∀ k₁ k₂, k₁ ≤ k₂ → (seq k₂).1 ⊆ (seq k₁).1 := fun k₁ k₂ hle ↦ by
    induction hle with
    | refl => exact Set.Subset.rfl
    | @step m _ ih => exact Set.Subset.trans (fun _ hr ↦ hr.1) ih
  let val : ℤ → α := fun n ↦ (seq ((hidx_surj n).choose + 1)).2.1
  refine ⟨val, fun S R ↦ ?_⟩
  let K : ℕ := S.sup (fun n ↦ (hidx_surj n).choose + 1)
  have hK_inf : (seq K).1.Infinite := (seq K).2.2
  obtain ⟨r, hrK, hrR⟩ := hK_inf.exists_gt R
  refine ⟨r, hrR.le, fun n hn ↦ ?_⟩
  have hnK : (hidx_surj n).choose + 1 ≤ K :=
    Finset.le_sup (f := fun m ↦ (hidx_surj m).choose + 1) hn
  have hrn : r ∈ (seq ((hidx_surj n).choose + 1)).1 := hI_sub _ _ hnK hrK
  have hspec : f r (idx (hidx_surj n).choose) = val n := hrn.2
  rwa [(hidx_surj n).choose_spec] at hspec

/-- Bi-infinite geodesic construction from `Infinite (G ⧸ K)`, local finiteness, and connectedness
(Lemma 3.4). -/
theorem exists_biinfinite_geodesic_of_infinite {S : Set G} {K : Subgroup G}
    (hLF : (connerMihalikGraph S K).LocallyFinite)
    (hGen : Subgroup.closure S = ⊤)
    [Infinite (G ⧸ K)] :
    ∃ γ : ℤ → G ⧸ K,
      γ 0 = ((1 : G) : G ⧸ K) ∧
      (∀ m n : ℤ, (connerMihalikGraph S K).dist (γ m) (γ n) = (m - n).natAbs) ∧
      (∀ n : ℤ, (connerMihalikGraph S K).Adj (γ n) (γ (n + 1))) := by
  classical
  have hconn := connerMihalikGraph_connected (K := K) hGen
  have hex2r : ∀ r : ℕ, ∃ γr : Fin (2 * r + 1) → G ⧸ K,
      ∀ i j : Fin (2 * r + 1),
        (connerMihalikGraph S K).dist (γr i) (γr j) = Nat.dist i.1 j.1 := fun r ↦ by
    obtain ⟨q, hq⟩ := exists_cosetNorm_eq hLF hconn (2 * r)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨γr, _, _, hdist, _⟩ := exists_geodesic_segment hGen g
    exact ⟨fun i ↦ γr ⟨i.1, by omega⟩, fun i j ↦ hdist ⟨i.1, by omega⟩ ⟨j.1, by omega⟩⟩
  let γr_fun : ∀ r : ℕ, Fin (2 * r + 1) → G ⧸ K := fun r ↦ (hex2r r).choose
  let g_shift : ℕ → G := fun r ↦ Quotient.out (γr_fun r ⟨r, by omega⟩)
  let γtilde : ℕ → ℤ → G ⧸ K := fun r n ↦
    if hn : n.natAbs ≤ r then (g_shift r)⁻¹ • γr_fun r ⟨(n + r).toNat, by omega⟩
    else ((1 : G) : G ⧸ K)
  have hγtilde_zero : ∀ r : ℕ, γtilde r 0 = ((1 : G) : G ⧸ K) := fun r ↦ by
    simp only [γtilde, Int.natAbs_zero, Nat.zero_le, ↓reduceDIte, zero_add]
    have hg : (g_shift r : G ⧸ K) = γr_fun r ⟨r, by omega⟩ := Quotient.out_eq' _
    change (g_shift r)⁻¹ • γr_fun r ⟨(r : ℤ).toNat, _⟩ = ((1 : G) : G ⧸ K)
    rw [show (⟨(r : ℤ).toNat, by omega⟩ : Fin (2 * r + 1)) = ⟨r, by omega⟩ from rfl, ← hg]
    change (((g_shift r)⁻¹ * g_shift r : G) : G ⧸ K) = ((1 : G) : G ⧸ K); rw [inv_mul_cancel]
  have hγtilde_dist : ∀ (r : ℕ) {m n : ℤ}, m.natAbs ≤ r → n.natAbs ≤ r →
      (connerMihalikGraph S K).dist (γtilde r m) (γtilde r n) = (m - n).natAbs :=
    fun r m n hm hn ↦ by
      simp only [γtilde, hm, hn, ↓reduceDIte, connerMihalikGraph_dist_smul]
      rw [(hex2r r).choose_spec]; change Nat.dist (m + r).toNat (n + r).toNat = (m - n).natAbs
      rw [Nat.dist_eq_max_sub_min]; omega
  have hfin : ∀ n : ℤ, (Set.range fun r ↦ γtilde r n).Finite := fun n ↦
    (finite_cosetBall hLF n.natAbs ((1 : G) : G ⧸ K)).subset (by
      rintro _ ⟨r, rfl⟩
      rw [mem_cosetBall_one_iff hconn]
      by_cases hn : n.natAbs ≤ r
      · rw [cosetNorm_def, ← hγtilde_zero r, hγtilde_dist r (by simp) hn]; simp
      · simp [γtilde, hn])
  obtain ⟨γ, hγ⟩ := exists_pointwise_limit_of_finite_fibers γtilde hfin
  have hdist : ∀ m n : ℤ, (connerMihalikGraph S K).dist (γ m) (γ n) = (m - n).natAbs :=
    fun m n ↦ by
      obtain ⟨r, hr, hr_eq⟩ := hγ {m, n} (max m.natAbs n.natAbs)
      rw [← hr_eq m (by simp), ← hr_eq n (by simp)]
      exact hγtilde_dist r ((le_max_left _ _).trans hr) ((le_max_right _ _).trans hr)
  refine ⟨γ, ?_, hdist, fun n ↦ ?_⟩
  · obtain ⟨r, _, hr0⟩ := hγ {0} 0
    exact (hr0 0 (by simp)).symm.trans (hγtilde_zero r)
  · rw [← SimpleGraph.dist_eq_one_iff_adj, hdist n (n + 1)]; omega

/-- **Lemma 3.4**: there exists a bi-infinite geodesic `γ : ℤ → G ⧸ K` in
$\Lambda(S, K, G)$ with `γ 0 = K`. -/
theorem exists_biinfinite_geodesic {S : Set G} {K : Subgroup G}
    (hComm : Subgroup.Commensurable.commensurator K = ⊤)
    (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    (hTK : ∃ T : Finset G, (T : Set G) ⊆ S ∧ Subgroup.closure (T : Set G) = K)
    (hEnd : tildeEndCount G K = 1) :
    ∃ γ : ℤ → G ⧸ K,
      γ 0 = ((1 : G) : G ⧸ K) ∧
      (∀ m n : ℤ, (connerMihalikGraph S K).dist (γ m) (γ n) = (m - n).natAbs) ∧
      (∀ n : ℤ, (connerMihalikGraph S K).Adj (γ n) (γ (n + 1))) := by
  let hLF := connerMihalikGraph_locallyFinite hComm hFin
  have _ : Infinite (G ⧸ K) := infinite_quotient_of_isOneEnded hLF
    (connerMihalikGraph_connected hGen)
    (connerMihalikGraph_isOneEnded hComm hFin hGen hTK hEnd)
  exact exists_biinfinite_geodesic_of_infinite hLF hGen

/-- **Lemma 3.5**: if `γ : ℤ → G ⧸ K` is a bi-infinite geodesic in
$\Lambda(S, K, G)$ with `γ 0 = K`, then `cosetNbhd S K L (γ '' {n | 0 ≤ n}) ∩
cosetNbhd S K L (γ '' {n | n ≤ 0}) ⊆ cosetBall S K (3 * L) K`. -/
theorem nbhd_geodesic_inter_subset_ball {S : Set G} {K : Subgroup G} (L : ℕ) {γ : ℤ → G ⧸ K}
    (h0 : γ 0 = ((1 : G) : G ⧸ K))
    (hgeod : ∀ m n : ℤ, (connerMihalikGraph S K).dist (γ m) (γ n) = (m - n).natAbs) :
    cosetNbhd S K L (γ '' { n : ℤ | 0 ≤ n }) ∩
        cosetNbhd S K L (γ '' { n : ℤ | n ≤ 0 }) ⊆
      cosetBall S K (3 * L) ((1 : G) : G ⧸ K) := by
  rintro x ⟨⟨_, ⟨m, hm, rfl⟩, p₁, hp₁⟩, ⟨_, ⟨k, hk, rfl⟩, p₂, hp₂⟩⟩
  have hdist_mk : (m - k).natAbs ≤ 2 * L := by
    rw [← hgeod m k]
    refine (SimpleGraph.dist_le (p₁.reverse.append p₂)).trans ?_
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; omega
  have hm_le : m.natAbs ≤ 2 * L := by change 0 ≤ m at hm; change k ≤ 0 at hk; omega
  have hwalk0m : ∃ q : (connerMihalikGraph S K).Walk ((1 : G) : G ⧸ K) (γ m),
      q.length ≤ 2 * L := by
    by_cases hm0 : m = 0
    · subst hm0; rw [h0]; exact ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩
    · have hpos : 0 < (connerMihalikGraph S K).dist ((1 : G) : G ⧸ K) (γ m) := by
        rw [← h0, hgeod 0 m]; omega
      have hreach : (connerMihalikGraph S K).Reachable ((1 : G) : G ⧸ K) (γ m) := by
        by_contra hnot; rw [SimpleGraph.dist_eq_zero_of_not_reachable hnot] at hpos; omega
      obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
      exact ⟨q, by rw [hq, ← h0, hgeod 0 m]; simpa using hm_le⟩
  obtain ⟨q, hq⟩ := hwalk0m
  refine ⟨q.append p₁.reverse, ?_⟩
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; omega

end GeodesicLemmas

end Papers.arxiv_1711_02251

end
