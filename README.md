# Disproof and sharp repair of Graffiti.pc Conjecture 422d

Ronak Patel (Avon Labs) · Apache-2.0

For a finite simple graph $G = (V, E)$ with independent domination number $i(G)$ and neighbor-dominator set $D = \{v \in V : \exists u \ne v,\, N[u] \subseteq N[v]\}$, Graffiti.pc Conjecture 422d (DeLaViña, December 8, 2010) asks whether every connected graph on $n > 3$ vertices satisfies
$$i(G) \le \alpha(G[V \setminus D]) + \lfloor(|E(G[D])| + 1)/3\rfloor.$$

We refute Conjecture 422d on an explicit $16$-vertex connected graph $G_4$ ($i(G_4) = 4 > 3 = 2 + \lfloor(4 + 1)/3\rfloor$), extend it to an infinite connected family $G_k$ on $4k$ vertices ($k \ge 2$) with $D$ symmetric under closed-neighborhood inclusion, $\alpha(G_k[V \setminus D]) = 2$, $|E(G_k[D])| = k$, and $i(G_k) = k$ (giving unbounded deficit as $k \to \infty$), and prove the sharp universal repair $i(G) \le \alpha(G[V \setminus D]) + |E(G[D])|$ together with the positive $E(G[D]) = \emptyset$ dichotomy corollary.

## Lean declarations

- `NeighborDomIndepDom.not_conjecture422d`: disproves Conjecture 422d explicitly using `twinBridgeGraph 4` ($16$ vertices).
- `NeighborDomIndepDom.twinBridgeGraph_invariants`: establishes exact connectivity, symmetry of $D$, $\alpha(G[V \setminus D]) = 2$, $|E(G[D])| = k$, and $i(G) = k$ for every $k \ge 2$.
- `NeighborDomIndepDom.indepDom_le_indep_compl_add_edges`: proves the universal tight bound $i(G) \le \alpha(G[V \setminus D]) + |E(G[D])|$ for all finite simple graphs.
- `NeighborDomIndepDom.conjecture422d_of_no_internal_edges`: shows Conjecture 422d holds whenever $|E(G[D])| = 0$.

All definitions use standard decidable finite-set quantification, all proofs in `Solution.lean` are deductive with zero `sorry`, `admit`, or `native_decide`, depend solely on `[propext, Classical.choice, Quot.sound]`, and are verified across Lean, `leanchecker`, `nanoda`, and `con-ron`.

## Reproduction

```sh
sha256sum -c SHA256SUMS.txt
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Acyclic
lake build
lake env lean -DwarningAsError=true Challenge.lean
lake env leanchecker -v Solution Challenge
python3 verify.py
```

The pinned toolchain is Lean `v4.35.0-rc2`. `Challenge.lean` states the standalone canonical definitions and target theorems, and `Solution.lean` provides the complete deductive proofs. A standalone Python script (`verify.py`) independently checks all connected graphs of orders $4, 5, 6$ and $G_k$ for $2 \le k \le 9$.

## Provenance

DeLaViña's *Written on the Wall II* catalog lists entry 422d (December 8, 2010) as open. DeLaViña, Pepper, and Waller (*Congressus Numerantium*, 2011) studied independent domination without resolving 422d. Searches on November 27, 2026 across public literature, public verification ledgers, Palomar Registry, Zenodo, and public GitHub repositories located no prior disproof, proof, or formalization of Conjecture 422d. Worldwide priority is not guaranteed. [Original list](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf) · [2011 paper](https://www.uhd.edu/documents/academics/sciences/dpw-cn2011.pdf)

An AI assistant helped discover the counterexample family and universal repair proof, formalize the Lean proofs, and prepare the manuscript. Human peer review is pending.
