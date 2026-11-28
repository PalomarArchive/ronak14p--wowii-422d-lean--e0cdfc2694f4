-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Canonical Challenge: Disproof and Sharp Repair of Graffiti.pc Conjecture 422d

Standalone challenge definitions and target theorems for *Written on the Wall II* Entry 422d
(announced December 8, 2010), its 16-vertex disproof (`twinBridgeGraph 4`), infinite
`(4 * k)`-vertex counterexample family, and sharp universal upper bound
`i(G) ≤ α(G[V \ D]) + |E(G[D])|`.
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

private axiom challenge_not_conjecture422d : ¬ Conjecture422d

private axiom challenge_twinBridgeGraph_invariants (k : ℕ) (hk : 2 ≤ k) :
    (twinBridgeGraph k).Connected ∧
    3 < Fintype.card (Fin (4 * k)) ∧
    neighborDominators (twinBridgeGraph k) =
      univ.filter (fun v : Fin (4 * k) => 2 * k ≤ v.val) ∧
    neighborDominated (twinBridgeGraph k) = neighborDominators (twinBridgeGraph k) ∧
    indepNumberInduced (twinBridgeGraph k) (univ \ neighborDominators (twinBridgeGraph k)) = 2 ∧
    edgeCountInduced (twinBridgeGraph k) (neighborDominators (twinBridgeGraph k)) = k ∧
    indepDomNumber (twinBridgeGraph k) = k

private axiom challenge_indepDom_le_indep_compl_add_edges
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    indepDomNumber G ≤
      indepNumberInduced G (univ \ neighborDominators G) +
        edgeCountInduced G (neighborDominators G)

private axiom challenge_conjecture422d_of_no_internal_edges
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : edgeCountInduced G (neighborDominators G) = 0) :
    indepDomNumber G ≤
      indepNumberInduced G (univ \ neighborDominators G) +
        (edgeCountInduced G (neighborDominators G) + 1) / 3

/-- **Disproof of WOWII Conjecture 422d** (`twinBridgeGraph 4` on `16` vertices gives
`i(G) = 4 > 3 = α(G[V \ D]) + ⌊(|E(G[D])| + 1) / 3⌋`). -/
theorem not_conjecture422d : ¬ Conjecture422d :=
  challenge_not_conjecture422d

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
    indepDomNumber (twinBridgeGraph k) = k :=
  challenge_twinBridgeGraph_invariants k hk

/-- **Sharp Universal Repair Theorem**: for EVERY finite simple graph `G`,
`i(G) ≤ α(G[V \ D]) + |E(G[D])|` (with optimal slope `1` witnessed by `twinBridgeGraph k`). -/
theorem indepDom_le_indep_compl_add_edges (G : SimpleGraph V) [DecidableRel G.Adj] :
    indepDomNumber G ≤
      indepNumberInduced G (univ \ neighborDominators G) +
        edgeCountInduced G (neighborDominators G) :=
  challenge_indepDom_le_indep_compl_add_edges G

/-- **Positive Dichotomy Corollary**: whenever `E(G[D])` is empty, `i(G) ≤ α(G[V \ D])` and
Conjecture 422d holds. -/
theorem conjecture422d_of_no_internal_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : edgeCountInduced G (neighborDominators G) = 0) :
    indepDomNumber G ≤
      indepNumberInduced G (univ \ neighborDominators G) +
        (edgeCountInduced G (neighborDominators G) + 1) / 3 :=
  challenge_conjecture422d_of_no_internal_edges G h0

end NeighborDomIndepDom

end
