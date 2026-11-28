-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Disproof and Sharp Repair of Graffiti.pc Conjecture 422d (Neighbor Dominators)

This module completely resolves Entry 422d of DeLaViña's *Written on the Wall II: Conjectures of
Graffiti.pc* (announced December 8, 2010):

> Let $G$ be a connected graph on $n > 3$ vertices and $D$ the set of vertices each of whose closed
> neighborhood contains the closed neighborhood of some other vertex. Then
> $i(G) \le \alpha(G[V - D]) + \lfloor(|E(G[D])| + 1)/3\rfloor$.

We prove four main results:
1. `NeighborDomIndepDom.not_conjecture422d`: disproves Conjecture 422d explicitly using the
   16-vertex connected graph `twinBridgeGraph 4` (`i(G) = 4 > 3 = α(G[V \ D]) + ⌊(|E(G[D])|+1)/3⌋`).
2. `NeighborDomIndepDom.twinBridgeGraph_invariants`: for every `k ≥ 2`, establishes exact values on
   `twinBridgeGraph k` (`4k` vertices, connected, `D` symmetric under closed-neighborhood inclusion,
   `α(G[V \ D]) = 2`, `|E(G[D])| = k`, `i(G) = k`), yielding unbounded counterexamples for `k ≥ 4`.
3. `NeighborDomIndepDom.indepDom_le_indep_compl_add_edges`: proves the universal tight upper bound
   `i(G) ≤ α(G[V \ D]) + |E(G[D])|` for every finite simple graph `G` (unit slope optimal by (2)).
4. `NeighborDomIndepDom.conjecture422d_of_no_internal_edges`: shows that whenever `|E(G[D])| = 0`,
   Conjecture 422d holds cleanly as `i(G) ≤ α(G[V \ D])`.
-/

namespace NeighborDomIndepDom

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Closed-neighborhood containment `N[u] ⊆ N[v]` (UHD Definition 120). -/
def ClosedNhdSub (G : SimpleGraph V) (u v : V) : Prop :=
  ∀ w : V, (w = u ∨ G.Adj u w) → (w = v ∨ G.Adj v w)

instance instDecidableClosedNhdSub (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    Decidable (ClosedNhdSub G u v) :=
  inferInstanceAs (Decidable (∀ w : V, (w = u ∨ G.Adj u w) → (w = v ∨ G.Adj v w)))

/-- Neighbor dominators `D(G)` (vertices `v` with `N[u] ⊆ N[v]` for some `u ≠ v`). -/
def neighborDominators (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter fun v => ∃ u : V, u ≠ v ∧ ClosedNhdSub G u v

/-- Neighbor-dominated vertices `{u : ∃ v ≠ u, N[u] ⊆ N[v]}`. -/
def neighborDominated (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter fun u => ∃ v : V, u ≠ v ∧ ClosedNhdSub G u v

/-- Independent dominating set `I` of `G` (UHD Definition 7). -/
def IsIndepDom (G : SimpleGraph V) (I : Finset V) : Prop :=
  (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧ ∀ v : V, v ∈ I ∨ ∃ u ∈ I, G.Adj u v

instance instDecidableIsIndepDom (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) :
    Decidable (IsIndepDom G I) :=
  inferInstanceAs
    (Decidable ((∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧ ∀ v : V, v ∈ I ∨ ∃ u ∈ I, G.Adj u v))

/-- Independent domination number `i(G)` (UHD Definition 7). -/
def indepDomNumber (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  if h : ((univ.powerset.filter (IsIndepDom G)).image Finset.card).Nonempty then
    ((univ.powerset.filter (IsIndepDom G)).image Finset.card).min' h
  else 0

/-- Independent subset `I ⊆ S` of `G[S]`. -/
def IsIndepIn (G : SimpleGraph V) (S I : Finset V) : Prop :=
  I ⊆ S ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

instance instDecidableIsIndepIn (G : SimpleGraph V) [DecidableRel G.Adj] (S I : Finset V) :
    Decidable (IsIndepIn G S I) :=
  inferInstanceAs (Decidable (I ⊆ S ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v))

/-- Independence number `α(G[S])` of the subgraph induced by `S` (UHD Definitions 5 & 100). -/
def indepNumberInduced (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (S.powerset.filter (IsIndepIn G S)).sup Finset.card

/-- Undirected edge finset `E(G[S])` of the induced subgraph `G[S]` (UHD Definitions 67 & 100). -/
def edgeSetInduced (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).image (fun p => s(p.1, p.2))

/-- Number of edges `|E(G[S])|` of the induced subgraph `G[S]`. -/
def edgeCountInduced (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (edgeSetInduced G S).card

/-- Graffiti.pc / *Written on the Wall II* Conjecture 422d (December 8, 2010):
for every connected simple graph `G` on `n > 3` vertices,
`i(G) ≤ α(G[V \ D]) + ⌊(|E(G[D])| + 1) / 3⌋`. -/
def Conjecture422d : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
    G.Connected → 3 < Fintype.card W →
    indepDomNumber G ≤
      indepNumberInduced G (univ \ neighborDominators G) +
        (edgeCountInduced G (neighborDominators G) + 1) / 3

/-- Directed adjacency helper for the `(4 * k)`-vertex counterexample family `G_k`. -/
def twinBridgeHalf (k : ℕ) (u v : Fin (4 * k)) : Prop :=
  (u.val < k ∧ v.val < k) ∨
  (k ≤ u.val ∧ u.val < 2 * k ∧ k ≤ v.val ∧ v.val < 2 * k) ∨
  (2 * k ≤ u.val ∧ u.val < 3 * k ∧ v.val = u.val + k) ∨
  (u.val < k ∧ (v.val = u.val + 2 * k ∨ v.val = u.val + 3 * k)) ∨
  (k ≤ u.val ∧ u.val < 2 * k ∧ (v.val = u.val + k ∨ v.val = u.val + 2 * k))

instance instDecidableTwinBridgeHalf (k : ℕ) (u v : Fin (4 * k)) :
    Decidable (twinBridgeHalf k u v) :=
  inferInstanceAs (Decidable (
    (u.val < k ∧ v.val < k) ∨
    (k ≤ u.val ∧ u.val < 2 * k ∧ k ≤ v.val ∧ v.val < 2 * k) ∨
    (2 * k ≤ u.val ∧ u.val < 3 * k ∧ v.val = u.val + k) ∨
    (u.val < k ∧ (v.val = u.val + 2 * k ∨ v.val = u.val + 3 * k)) ∨
    (k ≤ u.val ∧ u.val < 2 * k ∧ (v.val = u.val + k ∨ v.val = u.val + 2 * k))))

/-- Adjacency relation for `twinBridgeGraph k` on `4 * k` vertices. -/
def twinBridgeRel (k : ℕ) (u v : Fin (4 * k)) : Prop :=
  u ≠ v ∧ (twinBridgeHalf k u v ∨ twinBridgeHalf k v u)

instance instDecidableTwinBridgeRel (k : ℕ) (u v : Fin (4 * k)) :
    Decidable (twinBridgeRel k u v) :=
  inferInstanceAs (Decidable (u ≠ v ∧ (twinBridgeHalf k u v ∨ twinBridgeHalf k v u)))

/-- Explicit `(4 * k)`-vertex counterexample family `twinBridgeGraph k` (`2 ≤ k`), formed from
two `k`-cliques joined by `k` twin-edges forming `k` vertex-disjoint 4-claws/diamonds. -/
def twinBridgeGraph (k : ℕ) : SimpleGraph (Fin (4 * k)) where
  Adj := twinBridgeRel k
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

instance instDecidableAdjTwinBridgeGraph (k : ℕ) : DecidableRel (twinBridgeGraph k).Adj :=
  fun u v => instDecidableTwinBridgeRel k u v

/-! ### Part 1: Greedy Extension, Edge Membership, and Independent Domination -/

omit [Fintype V] in
lemma indepIn_insert (G : SimpleGraph V) {S I : Finset V} {x : V}
    (hI : IsIndepIn G S I) (hxS : x ∈ S) (hno : ∀ u ∈ I, ¬ G.Adj u x) :
    IsIndepIn G S (insert x I) := by
  refine ⟨Finset.insert_subset_iff.mpr ⟨hxS, hI.1⟩, ?_⟩
  intro u hu v hv hadj
  rcases Finset.mem_insert.mp hu with rfl | huI <;>
    rcases Finset.mem_insert.mp hv with rfl | hvI
  · exact G.loopless.irrefl _ hadj
  · exact hno v hvI hadj.symm
  · exact hno u huI hadj
  · exact hI.2 u huI v hvI hadj

omit [Fintype V] in
lemma mem_edgeSetInduced_iff (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {u v : V} :
    s(u, v) ∈ edgeSetInduced G S ↔ u ∈ S ∧ v ∈ S ∧ G.Adj u v := by
  unfold edgeSetInduced
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hab⟩
    · exact ⟨hb, ha, hab.symm⟩
  · rintro ⟨hu, hv, huv⟩
    exact ⟨u, v, ⟨⟨hu, hv⟩, huv⟩, rfl⟩

lemma exists_max_indepIn_aux (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∀ k : ℕ, ∀ I : Finset V, (S \ I).card = k → IsIndepIn G S I →
      ∃ J : Finset V, I ⊆ J ∧ IsIndepIn G S J ∧ ∀ x ∈ S \ J, ∃ u ∈ J, G.Adj u x := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro I hk hI
    by_cases hdom : ∀ x ∈ S \ I, ∃ u ∈ I, G.Adj u x
    · exact ⟨I, Finset.Subset.rfl, hI, hdom⟩
    · push Not at hdom
      obtain ⟨x, hx, hno⟩ := hdom
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
      have hxI : x ∉ I := (Finset.mem_sdiff.mp hx).2
      let I' := insert x I
      have hsub : S \ I' ⊂ S \ I := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨x, hx, fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self x I)⟩
        · intro y hy
          rw [Finset.mem_sdiff] at hy ⊢
          exact ⟨hy.1, fun hyI => hy.2 (Finset.mem_insert_of_mem hyI)⟩
      have hlt : (S \ I').card < k := hk ▸ Finset.card_lt_card hsub
      obtain ⟨J, hI'J, hJ, hJdom⟩ :=
        ih (S \ I').card hlt I' rfl (indepIn_insert G hI hxS hno)
      exact ⟨J, (Finset.subset_insert x I).trans hI'J, hJ, hJdom⟩

lemma exists_max_indepIn (G : SimpleGraph V) [DecidableRel G.Adj] (S I : Finset V)
    (hI : IsIndepIn G S I) :
    ∃ J : Finset V, I ⊆ J ∧ IsIndepIn G S J ∧ ∀ x ∈ S \ J, ∃ u ∈ J, G.Adj u x :=
  exists_max_indepIn_aux G S (S \ I).card I rfl hI

lemma exists_indepDom (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ J : Finset V, IsIndepDom G J := by
  have hempty : IsIndepIn G univ (∅ : Finset V) :=
    ⟨Finset.empty_subset _, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  obtain ⟨J, _, hJ, hdom⟩ := exists_max_indepIn G univ ∅ hempty
  refine ⟨J, hJ.2, fun v => ?_⟩
  by_cases hvJ : v ∈ J
  · exact Or.inl hvJ
  · exact Or.inr (hdom v (Finset.mem_sdiff.mpr ⟨mem_univ v, hvJ⟩))

lemma indepDom_set_nonempty (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((univ.powerset.filter (IsIndepDom G)).image Finset.card).Nonempty := by
  obtain ⟨J, hJ⟩ := exists_indepDom G
  exact ⟨J.card, Finset.mem_image.mpr
    ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (subset_univ J), hJ⟩, rfl⟩⟩

lemma indepDomNumber_le {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V}
    (hI : IsIndepDom G I) : indepDomNumber G ≤ I.card := by
  unfold indepDomNumber
  have hne := indepDom_set_nonempty G
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (subset_univ I), hI⟩, rfl⟩)

lemma exists_indepDom_eq_indepDomNumber (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ I : Finset V, IsIndepDom G I ∧ I.card = indepDomNumber G := by
  have hne := indepDom_set_nonempty G
  have hmem := Finset.min'_mem _ hne
  obtain ⟨I, hIf, hIcard⟩ := Finset.mem_image.mp hmem
  have hI : IsIndepDom G I := (Finset.mem_filter.mp hIf).2
  refine ⟨I, hI, ?_⟩
  unfold indepDomNumber
  simp only [hne, ↓reduceDIte]
  exact hIcard

lemma indepIn_le_indepNumberInduced (G : SimpleGraph V) [DecidableRel G.Adj] {S I : Finset V}
    (hI : IsIndepIn G S I) : I.card ≤ indepNumberInduced G S := by
  unfold indepNumberInduced
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hI.1, hI⟩)

/-! ### Part 2: Sharp Universal Repair Bound and Internal-Edge Dichotomy -/

/-- **Sharp Universal Repair Theorem**: for EVERY finite simple graph `G`,
`i(G) ≤ α(G[V \ D]) + |E(G[D])|`. -/
theorem indepDom_le_indep_compl_add_edges (G : SimpleGraph V) [DecidableRel G.Adj] :
    indepDomNumber G ≤
      indepNumberInduced G (univ \ neighborDominators G) +
        edgeCountInduced G (neighborDominators G) := by
  let D := neighborDominators G
  have hempty : IsIndepIn G (univ \ D) (∅ : Finset V) :=
    ⟨Finset.empty_subset _, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  obtain ⟨I₀, _, hI₀, hI₀dom⟩ := exists_max_indepIn G (univ \ D) ∅ hempty
  have hI₀_univ : IsIndepIn G univ I₀ := ⟨subset_univ I₀, hI₀.2⟩
  obtain ⟨I, hI₀I, hI, hIdom⟩ := exists_max_indepIn G univ I₀ hI₀_univ
  have hI_dom : IsIndepDom G I := by
    refine ⟨hI.2, fun v => ?_⟩
    by_cases hv : v ∈ I
    · exact Or.inl hv
    · exact Or.inr (hIdom v (Finset.mem_sdiff.mpr ⟨mem_univ v, hv⟩))
  have hi_le : indepDomNumber G ≤ I.card := indepDomNumber_le hI_dom
  have hI₀_le : I₀.card ≤ indepNumberInduced G (univ \ D) :=
    indepIn_le_indepNumberInduced G hI₀
  have hpart : I₀ ∪ (I \ I₀) = I := Finset.union_sdiff_of_subset hI₀I
  have hcard_split : I.card = I₀.card + (I \ I₀).card := by
    have hcu : (I₀ ∪ (I \ I₀)).card = I₀.card + (I \ I₀).card :=
      Finset.card_union_of_disjoint disjoint_sdiff_self_right
    rwa [hpart] at hcu
  have hsdiff_sub_D : ∀ v ∈ I \ I₀, v ∈ D := by
    intro v hv
    by_contra hvD
    have hv_not_I₀ : v ∉ I₀ := (Finset.mem_sdiff.mp hv).2
    have hv_diff : v ∈ (univ \ D) \ I₀ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ v, hvD⟩, hv_not_I₀⟩
    obtain ⟨u, huI₀, huv⟩ := hI₀dom v hv_diff
    exact hI.2 u (hI₀I huI₀) v (Finset.mem_sdiff.mp hv).1 huv
  have hex_edge : ∀ v ∈ I \ I₀, ∃ u : V, u ∈ D ∧ u ∉ I ∧ G.Adj v u := by
    intro v hv
    have hvD := hsdiff_sub_D v hv
    have hspec : ∃ u : V, u ≠ v ∧ ClosedNhdSub G u v := by
      simpa only [D, neighborDominators, Finset.mem_filter, mem_univ, true_and] using hvD
    obtain ⟨u, hne, hsub⟩ := hspec
    have hvu : G.Adj v u := by
      rcases hsub u (Or.inl rfl) with heq | hadj
      · exact False.elim (hne heq)
      · exact hadj
    have hu_not_I : u ∉ I := fun huI =>
      hI.2 v (Finset.mem_sdiff.mp hv).1 u huI hvu
    have huD : u ∈ D := by
      by_contra huD'
      have hu_not_I₀ : u ∉ I₀ := fun h => hu_not_I (hI₀I h)
      have hu_diff : u ∈ (univ \ D) \ I₀ :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ u, huD'⟩, hu_not_I₀⟩
      obtain ⟨z, hzI₀, hzu⟩ := hI₀dom u hu_diff
      rcases hsub z (Or.inr hzu.symm) with hzv | hvz
      · subst hzv
        exact (Finset.mem_sdiff.mp hv).2 hzI₀
      · exact hI.2 v (Finset.mem_sdiff.mp hv).1 z (hI₀I hzI₀) hvz
    exact ⟨u, huD, hu_not_I, hvu⟩
  let f : { v : V // v ∈ I \ I₀ } → { e : Sym2 V // e ∈ edgeSetInduced G D } := fun x =>
    let h := Classical.choose_spec (hex_edge x.1 x.2)
    ⟨s(x.1, Classical.choose (hex_edge x.1 x.2)),
      (mem_edgeSetInduced_iff G).mpr ⟨hsdiff_sub_D x.1 x.2, h.1, h.2.2⟩⟩
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ heq
    have hval := congrArg Subtype.val heq
    dsimp only [f] at hval
    have h1 := Classical.choose_spec (hex_edge x₁.1 x₁.2)
    have h2 := Classical.choose_spec (hex_edge x₂.1 x₂.2)
    rcases Sym2.eq_iff.mp hval with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact Subtype.ext hx
    · exfalso
      exact h2.2.1 (hx ▸ (Finset.mem_sdiff.mp x₁.2).1)
  have hcard_le : (I \ I₀).card ≤ edgeCountInduced G D := by
    have h := Fintype.card_le_of_injective f hf_inj
    simpa only [Fintype.card_coe, edgeCountInduced] using h
  dsimp only [D] at hI₀_le hcard_le
  omega

/-- **Positive Dichotomy Corollary**: whenever `E(G[D])` is empty, `i(G) ≤ α(G[V \ D])` and
Conjecture 422d holds. -/
theorem conjecture422d_of_no_internal_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : edgeCountInduced G (neighborDominators G) = 0) :
    indepDomNumber G ≤
      indepNumberInduced G (univ \ neighborDominators G) +
        (edgeCountInduced G (neighborDominators G) + 1) / 3 := by
  have h := indepDom_le_indep_compl_add_edges G
  omega

/-! ### Part 3: Exact Parameters for `twinBridgeGraph k` and Disproof of 422d -/

lemma twinBridgeGraph_adj_iff (k : ℕ) (u v : Fin (4 * k)) :
    (twinBridgeGraph k).Adj u v ↔
      u ≠ v ∧ (twinBridgeHalf k u v ∨ twinBridgeHalf k v u) :=
  Iff.rfl

lemma twinBridgeGraph_adj_of_lt_k (k : ℕ) {u v : Fin (4 * k)} (hu : u.val < k) :
    (twinBridgeGraph k).Adj u v ↔
      u ≠ v ∧ (v.val < k ∨ v.val = u.val + 2 * k ∨ v.val = u.val + 3 * k) := by
  rw [twinBridgeGraph_adj_iff]
  unfold twinBridgeHalf
  constructor
  · rintro ⟨hne, h | h⟩
    · refine ⟨hne, ?_⟩; rcases h with _ | _ | _ | _ | _ <;> omega
    · refine ⟨hne, ?_⟩; rcases h with _ | _ | _ | _ | _ <;> omega
  · rintro ⟨hne, h⟩
    refine ⟨hne, Or.inl ?_⟩
    rcases h with h1 | h2 | h3
    · exact Or.inl ⟨hu, h1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, Or.inl h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, Or.inr h3⟩)))

lemma twinBridgeGraph_adj_of_ge_k_lt_2k (k : ℕ) {u v : Fin (4 * k)}
    (hu1 : k ≤ u.val) (hu2 : u.val < 2 * k) :
    (twinBridgeGraph k).Adj u v ↔
      u ≠ v ∧ ((k ≤ v.val ∧ v.val < 2 * k) ∨ v.val = u.val + k ∨ v.val = u.val + 2 * k) := by
  rw [twinBridgeGraph_adj_iff]
  unfold twinBridgeHalf
  constructor
  · rintro ⟨hne, h | h⟩
    · refine ⟨hne, ?_⟩; rcases h with _ | _ | _ | _ | _ <;> omega
    · refine ⟨hne, ?_⟩; rcases h with _ | _ | _ | _ | _ <;> omega
  · rintro ⟨hne, h⟩
    refine ⟨hne, Or.inl ?_⟩
    rcases h with ⟨h1, h2⟩ | h3 | h4
    · exact Or.inr (Or.inl ⟨hu1, hu2, h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hu1, hu2, Or.inl h3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hu1, hu2, Or.inr h4⟩)))

lemma twinBridgeGraph_adj_of_ge_2k_lt_3k (k : ℕ) {u v : Fin (4 * k)}
    (hu1 : 2 * k ≤ u.val) (hu2 : u.val < 3 * k) :
    (twinBridgeGraph k).Adj u v ↔
      v.val + 2 * k = u.val ∨ v.val + k = u.val ∨ v.val = u.val + k := by
  rw [twinBridgeGraph_adj_iff]
  unfold twinBridgeHalf
  have hvLt := v.isLt
  constructor
  · rintro ⟨hne, h | h⟩
    · rcases h with _ | _ | _ | _ | _ <;> omega
    · rcases h with _ | _ | _ | _ | _ <;> omega
  · intro h
    refine ⟨fun heq => by have := congrArg Fin.val heq; omega, ?_⟩
    rcases h with h1 | h2 | h3
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl (by omega)⟩))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, Or.inl (by omega)⟩))))
    · refine Or.inl (Or.inr (Or.inr (Or.inl ⟨hu1, hu2, h3⟩)))

lemma twinBridgeGraph_adj_of_ge_3k (k : ℕ) {u v : Fin (4 * k)} (hu1 : 3 * k ≤ u.val) :
    (twinBridgeGraph k).Adj u v ↔
      v.val + 3 * k = u.val ∨ v.val + 2 * k = u.val ∨ v.val + k = u.val := by
  rw [twinBridgeGraph_adj_iff]
  unfold twinBridgeHalf
  have huLt := u.isLt
  have hvLt := v.isLt
  constructor
  · rintro ⟨hne, h | h⟩
    · rcases h with _ | _ | _ | _ | _ <;> omega
    · rcases h with _ | _ | _ | _ | _ <;> omega
  · intro h
    refine ⟨fun heq => by have := congrArg Fin.val heq; omega, Or.inr ?_⟩
    rcases h with h1 | h2 | h3
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inr (by omega)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, Or.inr (by omega)⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))

lemma twinBridgeGraph_connected (k : ℕ) (hk : 2 ≤ k) : (twinBridgeGraph k).Connected := by
  let x0 : Fin (4 * k) := ⟨0, by omega⟩
  let y0 : Fin (4 * k) := ⟨k, by omega⟩
  let a0 : Fin (4 * k) := ⟨2 * k, by omega⟩
  have hax : (twinBridgeGraph k).Adj x0 a0 :=
    (twinBridgeGraph_adj_of_lt_k k (u := x0) (by simp [x0]; omega)).mpr
      ⟨fun h => by have := congrArg Fin.val h; simp [x0, a0] at this; omega,
       Or.inr (Or.inl (by simp [x0, a0]))⟩
  have hay : (twinBridgeGraph k).Adj y0 a0 :=
    (twinBridgeGraph_adj_of_ge_k_lt_2k k (u := y0) (by simp [y0]) (by simp [y0]; omega)).mpr
      ⟨fun h => by have := congrArg Fin.val h; simp [y0, a0] at this; omega,
       Or.inr (Or.inl (by simp [y0, a0]; omega))⟩
  have hyx : (twinBridgeGraph k).Reachable y0 x0 := hay.reachable.trans hax.symm.reachable
  have hreach0 : ∀ u : Fin (4 * k), (twinBridgeGraph k).Reachable u x0 := by
    intro u
    by_cases hu0 : u.val = 0
    · have hu_eq : u = x0 := Fin.ext hu0
      rw [hu_eq]
    · by_cases hX : u.val < k
      · exact ((twinBridgeGraph_adj_of_lt_k k hX).mpr
          ⟨fun h => hu0 (congrArg Fin.val h), Or.inl (by simp [x0]; omega)⟩).reachable
      · by_cases huk : u.val = k
        · have hu_eq : u = y0 := Fin.ext huk
          rw [hu_eq]
          exact hyx
        · by_cases hY : u.val < 2 * k
          · exact ((twinBridgeGraph_adj_of_ge_k_lt_2k k (by omega) hY).mpr
              ⟨fun h => huk (congrArg Fin.val h),
               Or.inl ⟨by simp [y0], by simp [y0]; omega⟩⟩).reachable.trans hyx
          · by_cases hA : u.val < 3 * k
            · let xu : Fin (4 * k) := ⟨u.val - 2 * k, by omega⟩
              have hux : (twinBridgeGraph k).Adj u xu :=
                (twinBridgeGraph_adj_of_ge_2k_lt_3k k (by omega) hA).mpr
                  (Or.inl (by simp [xu]; omega))
              by_cases hxu0 : xu.val = 0
              · have hx_eq : xu = x0 := Fin.ext hxu0
                rw [hx_eq] at hux
                exact hux.reachable
              · exact hux.reachable.trans ((twinBridgeGraph_adj_of_lt_k k (u := xu)
                  (by simp [xu]; omega)).mpr
                  ⟨fun h => hxu0 (congrArg Fin.val h), Or.inl (by simp [x0]; omega)⟩).reachable
            · let xu : Fin (4 * k) := ⟨u.val - 3 * k, by have := u.isLt; omega⟩
              have hux : (twinBridgeGraph k).Adj u xu :=
                (twinBridgeGraph_adj_of_ge_3k k (by omega)).mpr (Or.inl (by simp [xu]; omega))
              by_cases hxu0 : xu.val = 0
              · have hx_eq : xu = x0 := Fin.ext hxu0
                rw [hx_eq] at hux
                exact hux.reachable
              · exact hux.reachable.trans ((twinBridgeGraph_adj_of_lt_k k (u := xu)
                  (by simp [xu]; omega)).mpr
                  ⟨fun h => hxu0 (congrArg Fin.val h), Or.inl (by simp [x0]; omega)⟩).reachable
  have : Nonempty (Fin (4 * k)) := ⟨x0⟩
  exact ⟨fun u v => (hreach0 u).trans (hreach0 v).symm⟩

lemma twinBridge_closedNhdSub_iff (k : ℕ) (hk : 2 ≤ k) {u v : Fin (4 * k)} (hne : u ≠ v) :
    ClosedNhdSub (twinBridgeGraph k) u v ↔
      (2 * k ≤ u.val ∧ u.val < 3 * k ∧ v.val = u.val + k) ∨
      (2 * k ≤ v.val ∧ v.val < 3 * k ∧ u.val = v.val + k) := by
  have hneval : u.val ≠ v.val := fun h => hne (Fin.ext h)
  have huLt := u.isLt
  have hvLt := v.isLt
  constructor
  · intro hsub
    have huv : (twinBridgeGraph k).Adj u v := by
      rcases hsub u (Or.inl rfl) with heq | hadj
      · exact False.elim (hne heq)
      · exact hadj.symm
    by_cases hX : u.val < k
    · rw [twinBridgeGraph_adj_of_lt_k k hX] at huv
      have hu'Bound : (if u.val = 0 then 1 else 0) < 4 * k := by split_ifs <;> omega
      let u' : Fin (4 * k) := ⟨if u.val = 0 then 1 else 0, hu'Bound⟩
      have hu'Lt : u'.val < k := by dsimp [u']; split_ifs <;> omega
      have huu' : (twinBridgeGraph k).Adj u u' :=
        (twinBridgeGraph_adj_of_lt_k k hX).mpr
          ⟨fun h => by have := congrArg Fin.val h; dsimp [u'] at this; split_ifs at this <;> omega,
           Or.inl hu'Lt⟩
      rcases hsub u' (Or.inr huu') with rfl | hvu'
      · let bu : Fin (4 * k) := ⟨3 * k + u.val, by omega⟩
        have hubu : (twinBridgeGraph k).Adj u bu :=
          (twinBridgeGraph_adj_of_lt_k k hX).mpr
            ⟨fun h => by have := congrArg Fin.val h; dsimp [bu] at this; omega,
             Or.inr (Or.inr (by simp [bu]; omega))⟩
        rcases hsub bu (Or.inr hubu) with hbe | hvbu
        · have := congrArg Fin.val hbe; dsimp [bu, u'] at this; split_ifs at this <;> omega
        · rw [twinBridgeGraph_adj_of_lt_k k hu'Lt] at hvbu
          rcases hvbu with ⟨_, hb1 | hb2 | hb3⟩ <;> simp [bu, u'] at * <;> omega
      · rcases huv.2 with hvX | hvA | hvB
        · let bu : Fin (4 * k) := ⟨3 * k + u.val, by omega⟩
          have hubu : (twinBridgeGraph k).Adj u bu :=
            (twinBridgeGraph_adj_of_lt_k k hX).mpr
              ⟨fun h => by have := congrArg Fin.val h; dsimp [bu] at this; omega,
               Or.inr (Or.inr (by simp [bu]; omega))⟩
          rcases hsub bu (Or.inr hubu) with hbe | hvbu
          · have := congrArg Fin.val hbe; simp [bu] at this; omega
          · rw [twinBridgeGraph_adj_of_lt_k k hvX] at hvbu
            simp [bu] at hvbu; omega
        · rw [twinBridgeGraph_adj_of_ge_2k_lt_3k k (by omega) (by omega)] at hvu'
          dsimp [u'] at hvu'; split_ifs at hvu' <;> omega
        · rw [twinBridgeGraph_adj_of_ge_3k k (by omega)] at hvu'
          dsimp [u'] at hvu'; split_ifs at hvu' <;> omega
    · by_cases hY : u.val < 2 * k
      · rw [twinBridgeGraph_adj_of_ge_k_lt_2k k (by omega) hY] at huv
        have hu'Bound : (if u.val = k then k + 1 else k) < 4 * k := by split_ifs <;> omega
        let u' : Fin (4 * k) := ⟨if u.val = k then k + 1 else k, hu'Bound⟩
        have hu'1 : k ≤ u'.val := by dsimp [u']; split_ifs <;> omega
        have hu'2 : u'.val < 2 * k := by dsimp [u']; split_ifs <;> omega
        have huu' : (twinBridgeGraph k).Adj u u' :=
          (twinBridgeGraph_adj_of_ge_k_lt_2k k (by omega) hY).mpr
            ⟨fun h => by have := congrArg Fin.val h; dsimp [u'] at this; split_ifs at this <;> omega,
             Or.inl ⟨hu'1, hu'2⟩⟩
        rcases hsub u' (Or.inr huu') with rfl | hvu'
        · let bu : Fin (4 * k) := ⟨u.val + 2 * k, by omega⟩
          have hubu : (twinBridgeGraph k).Adj u bu :=
            (twinBridgeGraph_adj_of_ge_k_lt_2k k (by omega) hY).mpr
              ⟨fun h => by have := congrArg Fin.val h; dsimp [bu] at this; omega,
               Or.inr (Or.inr (by simp [bu]))⟩
          rcases hsub bu (Or.inr hubu) with hbe | hvbu
          · have := congrArg Fin.val hbe; dsimp [bu, u'] at this; split_ifs at this <;> omega
          · rw [twinBridgeGraph_adj_of_ge_k_lt_2k k hu'1 hu'2] at hvbu
            rcases hvbu with ⟨_, hb1 | hb2 | hb3⟩ <;> simp [bu, u'] at * <;> omega
        · rcases huv.2 with ⟨hv1, hv2⟩ | hvA | hvB
          · let bu : Fin (4 * k) := ⟨u.val + 2 * k, by omega⟩
            have hubu : (twinBridgeGraph k).Adj u bu :=
              (twinBridgeGraph_adj_of_ge_k_lt_2k k (by omega) hY).mpr
                ⟨fun h => by have := congrArg Fin.val h; dsimp [bu] at this; omega,
                 Or.inr (Or.inr (by simp [bu]))⟩
            rcases hsub bu (Or.inr hubu) with hbe | hvbu
            · have := congrArg Fin.val hbe; simp [bu] at this; omega
            · rw [twinBridgeGraph_adj_of_ge_k_lt_2k k hv1 hv2] at hvbu
              simp [bu] at hvbu; omega
          · rw [twinBridgeGraph_adj_of_ge_2k_lt_3k k (by omega) (by omega)] at hvu'
            dsimp [u'] at hvu'; split_ifs at hvu' <;> omega
          · rw [twinBridgeGraph_adj_of_ge_3k k (by omega)] at hvu'
            dsimp [u'] at hvu'; split_ifs at hvu' <;> omega
      · by_cases hA : u.val < 3 * k
        · rw [twinBridgeGraph_adj_of_ge_2k_lt_3k k (by omega) hA] at huv
          let xu : Fin (4 * k) := ⟨u.val - 2 * k, by omega⟩
          let yu : Fin (4 * k) := ⟨u.val - k, by omega⟩
          have huxu : (twinBridgeGraph k).Adj u xu :=
            (twinBridgeGraph_adj_of_ge_2k_lt_3k k (by omega) hA).mpr (Or.inl (by simp [xu]; omega))
          have huyu : (twinBridgeGraph k).Adj u yu :=
            (twinBridgeGraph_adj_of_ge_2k_lt_3k k (by omega) hA).mpr
              (Or.inr (Or.inl (by simp [yu]; omega)))
          rcases huv with hvX | hvY | hvB
          · exfalso
            rcases hsub yu (Or.inr huyu) with hye | hvyu
            · have := congrArg Fin.val hye; simp [yu] at this; omega
            · rw [twinBridgeGraph_adj_of_lt_k k (by omega)] at hvyu
              simp [yu] at hvyu; omega
          · exfalso
            rcases hsub xu (Or.inr huxu) with hxe | hvxu
            · have := congrArg Fin.val hxe; simp [xu] at this; omega
            · rw [twinBridgeGraph_adj_of_ge_k_lt_2k k (by omega) (by omega)] at hvxu
              simp [xu] at hvxu; omega
          · exact Or.inl ⟨by omega, hA, hvB⟩
        · rw [twinBridgeGraph_adj_of_ge_3k k (by omega)] at huv
          let xu : Fin (4 * k) := ⟨u.val - 3 * k, by omega⟩
          let yu : Fin (4 * k) := ⟨u.val - 2 * k, by omega⟩
          have huxu : (twinBridgeGraph k).Adj u xu :=
            (twinBridgeGraph_adj_of_ge_3k k (by omega)).mpr (Or.inl (by simp [xu]; omega))
          have huyu : (twinBridgeGraph k).Adj u yu :=
            (twinBridgeGraph_adj_of_ge_3k k (by omega)).mpr
              (Or.inr (Or.inl (by simp [yu]; omega)))
          rcases huv with hvX | hvY | hvA
          · exfalso
            rcases hsub yu (Or.inr huyu) with hye | hvyu
            · have := congrArg Fin.val hye; simp [yu] at this; omega
            · rw [twinBridgeGraph_adj_of_lt_k k (by omega)] at hvyu
              simp [yu] at hvyu; omega
          · exfalso
            rcases hsub xu (Or.inr huxu) with hxe | hvxu
            · have := congrArg Fin.val hxe; simp [xu] at this; omega
            · rw [twinBridgeGraph_adj_of_ge_k_lt_2k k (by omega) (by omega)] at hvxu
              simp [xu] at hvxu; omega
          · exact Or.inr ⟨by omega, by omega, hvA.symm⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) w hw
    · rcases hw with rfl | huw
      · right
        exact (twinBridgeGraph_adj_of_ge_3k k (by omega)).mpr (Or.inr (Or.inr h3.symm))
      · rw [twinBridgeGraph_adj_of_ge_2k_lt_3k k h1 h2] at huw
        rcases huw with hw1 | hw2 | hw3
        · right; exact (twinBridgeGraph_adj_of_ge_3k k (by omega)).mpr (Or.inl (by omega))
        · right; exact (twinBridgeGraph_adj_of_ge_3k k (by omega)).mpr (Or.inr (Or.inl (by omega)))
        · left; exact Fin.ext (by omega)
    · rcases hw with rfl | huw
      · right
        exact (twinBridgeGraph_adj_of_ge_2k_lt_3k k h1 h2).mpr (Or.inr (Or.inr h3))
      · rw [twinBridgeGraph_adj_of_ge_3k k (by omega)] at huw
        rcases huw with hw1 | hw2 | hw3
        · right; exact (twinBridgeGraph_adj_of_ge_2k_lt_3k k h1 h2).mpr (Or.inl (by omega))
        · right; exact (twinBridgeGraph_adj_of_ge_2k_lt_3k k h1 h2).mpr (Or.inr (Or.inl (by omega)))
        · left; exact Fin.ext (by omega)

/-- **Exact Invariants of the Counterexample Family `twinBridgeGraph k`** (`k ≥ 2`): connected of
order `4k > 3`, `D` equals the `2k` twin-vertices under both closed-neighborhood orientations,
`α(G[V \ D]) = 2`, `|E(G[D])| = k`, and `i(G) = k`, establishing unbounded deficit for `k ≥ 4` and
optimality of unit slope on `|E(G[D])|`. -/
theorem twinBridgeGraph_invariants (k : ℕ) (hk : 2 ≤ k) :
    (twinBridgeGraph k).Connected ∧
    3 < Fintype.card (Fin (4 * k)) ∧
    neighborDominators (twinBridgeGraph k) =
      univ.filter (fun v : Fin (4 * k) => 2 * k ≤ v.val) ∧
    neighborDominated (twinBridgeGraph k) = neighborDominators (twinBridgeGraph k) ∧
    indepNumberInduced (twinBridgeGraph k) (univ \ neighborDominators (twinBridgeGraph k)) = 2 ∧
    edgeCountInduced (twinBridgeGraph k) (neighborDominators (twinBridgeGraph k)) = k ∧
    indepDomNumber (twinBridgeGraph k) = k := by
  have hD_eq : neighborDominators (twinBridgeGraph k) =
      univ.filter (fun v : Fin (4 * k) => 2 * k ≤ v.val) := by
    ext v
    simp only [neighborDominators, Finset.mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨u, hne, hsub⟩
      rw [twinBridge_closedNhdSub_iff k hk hne] at hsub
      rcases hsub with ⟨_, _, hv⟩ | ⟨hv, _, _⟩ <;> omega
    · intro hv
      have hvLt := v.isLt
      by_cases hv3 : v.val < 3 * k
      · let bv : Fin (4 * k) := ⟨v.val + k, by omega⟩
        have hne : bv ≠ v := fun h => by have := congrArg Fin.val h; dsimp [bv] at this; omega
        refine ⟨bv, hne, ?_⟩
        rw [twinBridge_closedNhdSub_iff k hk hne]
        exact Or.inr ⟨hv, hv3, by simp [bv]⟩
      · let av : Fin (4 * k) := ⟨v.val - k, by omega⟩
        have hne : av ≠ v := fun h => by have := congrArg Fin.val h; dsimp [av] at this; omega
        refine ⟨av, hne, ?_⟩
        rw [twinBridge_closedNhdSub_iff k hk hne]
        exact Or.inl ⟨by simp [av]; omega, by simp [av]; omega, by simp [av]; omega⟩
  have hD_symm : neighborDominated (twinBridgeGraph k) = neighborDominators (twinBridgeGraph k) := by
    rw [hD_eq]
    ext u
    simp only [neighborDominated, Finset.mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨v, hne, hsub⟩
      rw [twinBridge_closedNhdSub_iff k hk hne] at hsub
      rcases hsub with ⟨hu, _, _⟩ | ⟨_, _, hu⟩ <;> omega
    · intro hu
      have huLt := u.isLt
      by_cases hu3 : u.val < 3 * k
      · let bu : Fin (4 * k) := ⟨u.val + k, by omega⟩
        have hne : u ≠ bu := fun h => by have := congrArg Fin.val h; dsimp [bu] at this; omega
        refine ⟨bu, hne, ?_⟩
        rw [twinBridge_closedNhdSub_iff k hk hne]
        exact Or.inl ⟨hu, hu3, by simp [bu]⟩
      · let au : Fin (4 * k) := ⟨u.val - k, by omega⟩
        have hne : u ≠ au := fun h => by have := congrArg Fin.val h; dsimp [au] at this; omega
        refine ⟨au, hne, ?_⟩
        rw [twinBridge_closedNhdSub_iff k hk hne]
        exact Or.inr ⟨by simp [au]; omega, by simp [au]; omega, by simp [au]; omega⟩
  refine ⟨twinBridgeGraph_connected k hk, by rw [Fintype.card_fin]; omega,
    hD_eq, hD_symm, ?_, ?_, ?_⟩
  · -- `α(G_k[V \ D]) = 2`
    apply le_antisymm
    · refine Finset.sup_le fun I hI => ?_
      have hIindep : IsIndepIn (twinBridgeGraph k)
          (univ \ neighborDominators (twinBridgeGraph k)) I := (Finset.mem_filter.mp hI).2
      let X : Finset (Fin (4 * k)) := univ.filter (fun v => v.val < k)
      let Y : Finset (Fin (4 * k)) := univ.filter (fun v => k ≤ v.val ∧ v.val < 2 * k)
      have hIX : (I ∩ X).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        by_contra hne
        have haI := (Finset.mem_inter.mp ha).1
        have hbI := (Finset.mem_inter.mp hb).1
        have haX : a.val < k := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2
        have hbX : b.val < k := (Finset.mem_filter.mp (Finset.mem_inter.mp hb).2).2
        have hadj := (twinBridgeGraph_adj_of_lt_k k haX).mpr ⟨hne, Or.inl hbX⟩
        exact hIindep.2 a haI b hbI hadj
      have hIY : (I ∩ Y).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        by_contra hne
        have haI := (Finset.mem_inter.mp ha).1
        have hbI := (Finset.mem_inter.mp hb).1
        have haY := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2
        have hbY := (Finset.mem_filter.mp (Finset.mem_inter.mp hb).2).2
        have hadj := (twinBridgeGraph_adj_of_ge_k_lt_2k k haY.1 haY.2).mpr ⟨hne, Or.inl hbY⟩
        exact hIindep.2 a haI b hbI hadj
      have hI_sub : I ⊆ (I ∩ X) ∪ (I ∩ Y) := by
        intro v hvI
        have hvComp := hIindep.1 hvI
        rw [hD_eq] at hvComp
        simp only [Finset.mem_sdiff, Finset.mem_filter, mem_univ, true_and, not_le] at hvComp
        by_cases hvX : v.val < k
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvI, Finset.mem_filter.mpr ⟨mem_univ _, hvX⟩⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨hvI, Finset.mem_filter.mpr ⟨mem_univ _, by omega, hvComp⟩⟩)
      have hcard := (Finset.card_le_card hI_sub).trans (Finset.card_union_le _ _)
      omega
    · let x0 : Fin (4 * k) := ⟨0, by omega⟩
      let y0 : Fin (4 * k) := ⟨k, by omega⟩
      let I₀ : Finset (Fin (4 * k)) := {x0, y0}
      have hne : x0 ≠ y0 := fun h => by have := congrArg Fin.val h; simp [x0, y0] at this; omega
      have hI₀ : IsIndepIn (twinBridgeGraph k) (univ \ neighborDominators (twinBridgeGraph k)) I₀ := by
        refine ⟨?_, ?_⟩
        · intro v hv
          rw [hD_eq]
          simp only [Finset.mem_sdiff, Finset.mem_filter, mem_univ, true_and, not_le]
          rcases Finset.mem_insert.mp hv with rfl | hy
          · simp [x0]; omega
          · rw [Finset.mem_singleton.mp hy]; simp [y0]; omega
        · intro u hu v hv hadj
          rcases Finset.mem_insert.mp hu with rfl | hu' <;>
            rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact (twinBridgeGraph k).loopless.irrefl _ hadj
          · rw [Finset.mem_singleton.mp hv'] at hadj
            rw [twinBridgeGraph_adj_of_lt_k k (u := x0) (by simp [x0]; omega)] at hadj
            simp [x0, y0] at hadj; omega
          · rw [Finset.mem_singleton.mp hu'] at hadj
            have hadj' := hadj.symm
            rw [twinBridgeGraph_adj_of_lt_k k (u := x0) (by simp [x0]; omega)] at hadj'
            simp [x0, y0] at hadj'; omega
          · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv'] at hadj
            exact (twinBridgeGraph k).loopless.irrefl _ hadj
      have hle := indepIn_le_indepNumberInduced (twinBridgeGraph k) hI₀
      rwa [Finset.card_pair hne] at hle
  · -- `|E(G_k[D])| = k`
    rw [hD_eq]
    let D := univ.filter (fun v : Fin (4 * k) => 2 * k ≤ v.val)
    let f : Fin k → { e : Sym2 (Fin (4 * k)) // e ∈ edgeSetInduced (twinBridgeGraph k) D } :=
      fun j =>
        let a : Fin (4 * k) := ⟨2 * k + j.val, by have := j.isLt; omega⟩
        let b : Fin (4 * k) := ⟨3 * k + j.val, by have := j.isLt; omega⟩
        have hadj : (twinBridgeGraph k).Adj a b :=
          (twinBridgeGraph_adj_of_ge_2k_lt_3k k (u := a) (by simp [a])
            (by simp [a]; have := j.isLt; omega)).mpr (Or.inr (Or.inr (by simp [a, b]; omega)))
        have haD : a ∈ D := Finset.mem_filter.mpr ⟨mem_univ _, by simp [a]⟩
        have hbD : b ∈ D := Finset.mem_filter.mpr ⟨mem_univ _, by simp [b]; omega⟩
        ⟨s(a, b), (mem_edgeSetInduced_iff (twinBridgeGraph k)).mpr ⟨haD, hbD, hadj⟩⟩
    have hf_bij : Function.Bijective f := by
      constructor
      · intro j₁ j₂ heq
        have hval := congrArg Subtype.val heq
        dsimp only [f] at hval
        rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, _⟩
        · have hv := congrArg Fin.val h1; dsimp at hv; exact Fin.ext (by omega)
        · exfalso; have hv := congrArg Fin.val h1; dsimp at hv; have := j₁.isLt; omega
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          rw [mem_edgeSetInduced_iff] at he
          rcases he with ⟨huD, hvD, huv⟩
          have hu2 : 2 * k ≤ u.val := (Finset.mem_filter.mp huD).2
          have hv2 : 2 * k ≤ v.val := (Finset.mem_filter.mp hvD).2
          by_cases hu3 : u.val < 3 * k
          · rw [twinBridgeGraph_adj_of_ge_2k_lt_3k k hu2 hu3] at huv
            have hv_eq : v.val = u.val + k := by omega
            refine ⟨⟨u.val - 2 * k, by omega⟩, Subtype.ext ?_⟩
            dsimp only [f]
            exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩)
          · rw [twinBridgeGraph_adj_of_ge_3k k (by omega)] at huv
            have hv_eq : v.val + k = u.val := by omega
            refine ⟨⟨v.val - 2 * k, by have := u.isLt; omega⟩, Subtype.ext ?_⟩
            dsimp only [f]
            rw [Sym2.eq_swap]
            exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩)
    have hcard := Fintype.card_of_bijective hf_bij
    simpa only [Fintype.card_fin, Fintype.card_coe, edgeCountInduced] using hcard.symm
  · -- `i(twinBridgeGraph k) = k`
    apply le_antisymm
    · let A : Finset (Fin (4 * k)) := univ.filter (fun v => 2 * k ≤ v.val ∧ v.val < 3 * k)
      let g : Fin k → { v : Fin (4 * k) // v ∈ A } := fun j =>
        ⟨⟨2 * k + j.val, by have := j.isLt; omega⟩,
         Finset.mem_filter.mpr ⟨mem_univ _, by simp, by simp; have := j.isLt; omega⟩⟩
      have hg_bij : Function.Bijective g := by
        constructor
        · intro j₁ j₂ heq
          have hv := congrArg (fun x => x.1.val) heq
          dsimp [g] at hv
          exact Fin.ext (by omega)
        · rintro ⟨v, hv⟩
          have hvA := (Finset.mem_filter.mp hv).2
          refine ⟨⟨v.val - 2 * k, by omega⟩, Subtype.ext (Fin.ext (by simp [g]; omega))⟩
      have hA_card : A.card = k := by
        have h := Fintype.card_of_bijective hg_bij
        simpa only [Fintype.card_fin, Fintype.card_coe] using h.symm
      have hA_dom : IsIndepDom (twinBridgeGraph k) A := by
        refine ⟨fun u hu v hv hadj => ?_, fun v => ?_⟩
        · have huA := (Finset.mem_filter.mp hu).2
          have hvA := (Finset.mem_filter.mp hv).2
          rw [twinBridgeGraph_adj_of_ge_2k_lt_3k k huA.1 huA.2] at hadj
          omega
        · by_cases hvX : v.val < k
          · let av : Fin (4 * k) := ⟨2 * k + v.val, by omega⟩
            have hav1 : 2 * k ≤ av.val := by dsimp [av]; omega
            have hav2 : av.val < 3 * k := by dsimp [av]; omega
            have hav3 : av.val = v.val + 2 * k := by dsimp [av]; omega
            have hadj : (twinBridgeGraph k).Adj v av :=
              (twinBridgeGraph_adj_of_lt_k k hvX).mpr
                ⟨fun h => by have hv' := congrArg Fin.val h; omega, Or.inr (Or.inl hav3)⟩
            exact Or.inr ⟨av, Finset.mem_filter.mpr ⟨mem_univ _, hav1, hav2⟩, hadj.symm⟩
          · by_cases hvY : v.val < 2 * k
            · let av : Fin (4 * k) := ⟨v.val + k, by omega⟩
              have hav1 : 2 * k ≤ av.val := by dsimp [av]; omega
              have hav2 : av.val < 3 * k := by dsimp [av]; omega
              have hav3 : av.val = v.val + k := rfl
              have hadj : (twinBridgeGraph k).Adj v av :=
                (twinBridgeGraph_adj_of_ge_k_lt_2k k (by omega) hvY).mpr
                  ⟨fun h => by have hv' := congrArg Fin.val h; omega, Or.inr (Or.inl hav3)⟩
              exact Or.inr ⟨av, Finset.mem_filter.mpr ⟨mem_univ _, hav1, hav2⟩, hadj.symm⟩
            · by_cases hvA : v.val < 3 * k
              · exact Or.inl (Finset.mem_filter.mpr ⟨mem_univ _, by omega, hvA⟩)
              · have hvLt := v.isLt
                let av : Fin (4 * k) := ⟨v.val - k, by omega⟩
                have hav1 : 2 * k ≤ av.val := by dsimp [av]; omega
                have hav2 : av.val < 3 * k := by dsimp [av]; omega
                have hav3 : av.val + k = v.val := by dsimp [av]; omega
                have hadj : (twinBridgeGraph k).Adj v av :=
                  (twinBridgeGraph_adj_of_ge_3k k (by omega)).mpr (Or.inr (Or.inr hav3))
                exact Or.inr ⟨av, Finset.mem_filter.mpr ⟨mem_univ _, hav1, hav2⟩, hadj.symm⟩
      exact (indepDomNumber_le hA_dom).trans hA_card.le
    · obtain ⟨I, hI, hIcard⟩ := exists_indepDom_eq_indepDomNumber (twinBridgeGraph k)
      let proj : Fin (4 * k) → Fin k := fun v => ⟨v.val % k, Nat.mod_lt _ (by omega)⟩
      have hmod (m : ℕ) (j : Fin k) : (m * k + j.val) % k = j.val := by
        induction m with
        | zero => simpa using Nat.mod_eq_of_lt j.isLt
        | succ m ih => rw [Nat.succ_mul, Nat.add_right_comm, Nat.add_mod_right, ih]
      have hsurj : I.image proj = univ := by
        ext j
        simp only [Finset.mem_image, mem_univ, iff_true]
        let aj : Fin (4 * k) := ⟨2 * k + j.val, by have := j.isLt; omega⟩
        rcases hI.2 aj with haj | ⟨u, huI, huaj⟩
        · refine ⟨aj, haj, Fin.ext ?_⟩
          dsimp [proj, aj]
          exact hmod 2 j
        · refine ⟨u, huI, Fin.ext ?_⟩
          have haj' := (twinBridgeGraph_adj_of_ge_2k_lt_3k k (u := aj) (by simp [aj])
            (by simp [aj]; have := j.isLt; omega)).mp huaj.symm
          dsimp [proj, aj] at haj' ⊢
          rcases haj' with h1 | h2 | h3
          · have hu_eq : u.val = j.val := by omega
            rw [hu_eq, Nat.mod_eq_of_lt j.isLt]
          · have hu_eq : u.val = 1 * k + j.val := by omega
            rw [hu_eq]
            exact hmod 1 j
          · have hu_eq : u.val = 3 * k + j.val := by omega
            rw [hu_eq]
            exact hmod 3 j
      have hle : (univ : Finset (Fin k)).card ≤ I.card := by
        rw [← hsurj]
        exact Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_fin] at hle
      omega

/-- **Disproof of WOWII Conjecture 422d** (`twinBridgeGraph 4` on `16` vertices gives
`i(G) = 4 > 3 = α(G[V \ D]) + ⌊(|E(G[D])| + 1) / 3⌋`). -/
theorem not_conjecture422d : ¬ Conjecture422d := by
  intro h
  obtain ⟨hconn, hcard, _, _, ha, he, hi⟩ := twinBridgeGraph_invariants 4 (by omega)
  have h4 := h (Fin (4 * 4)) (twinBridgeGraph 4) hconn hcard
  rw [ha, he, hi] at h4
  omega

end NeighborDomIndepDom

#print axioms NeighborDomIndepDom.not_conjecture422d
#print axioms NeighborDomIndepDom.twinBridgeGraph_invariants
#print axioms NeighborDomIndepDom.indepDom_le_indep_compl_add_edges
#print axioms NeighborDomIndepDom.conjecture422d_of_no_internal_edges
end
