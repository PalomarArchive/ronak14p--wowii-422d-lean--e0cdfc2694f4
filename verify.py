#!/usr/bin/env python3
# Copyright 2026 Ronak Patel (Avon Labs). SPDX-License-Identifier: Apache-2.0
"""Independent verification companion for WOWII Conjecture 422d."""

import sys


def adj_from_edges(n, edges):
    adj = [0] * n
    for u, v in edges:
        if u != v:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj


def is_connected(n, adj):
    if n == 0:
        return True
    seen = 1
    q = [0]
    while q:
        u = q.pop()
        nb = adj[u] & ~seen
        while nb:
            lsb = nb & -nb
            seen |= lsb
            q.append(lsb.bit_length() - 1)
            nb ^= lsb
    return seen == (1 << n) - 1


def indep_dom_number(n, adj):
    all_m = (1 << n) - 1
    closed = [adj[u] | (1 << u) for u in range(n)]
    best = n + 1

    def dfs(undom, forb, cur):
        nonlocal best
        if cur >= best:
            return
        if undom == 0:
            best = cur
            return
        w = (undom & -undom).bit_length() - 1
        opts = closed[w] & ~forb
        while opts:
            lsb = opts & -opts
            u = lsb.bit_length() - 1
            dfs(undom & ~closed[u], forb | closed[u], cur + 1)
            opts ^= lsb

    dfs(all_m, 0, 0)
    return best


def indep_number_subset(n, adj, mask):
    best = 0

    def dfs(cand, cur):
        nonlocal best
        if cur + cand.bit_count() <= best:
            return
        if cand == 0:
            best = cur
            return
        lsb = cand & -cand
        v = lsb.bit_length() - 1
        dfs(cand & ~lsb & ~adj[v], cur + 1)
        dfs(cand & ~lsb, cur)

    dfs(mask, 0)
    return best


def compute_invariants(n, adj):
    closed = [adj[u] | (1 << u) for u in range(n)]
    doms = 0
    domd = 0
    for v in range(n):
        for u in range(n):
            if u != v and (closed[u] & ~closed[v]) == 0:
                doms |= 1 << v
                domd |= 1 << u
    comp_d = ((1 << n) - 1) & ~doms
    alpha_comp = indep_number_subset(n, adj, comp_d)
    edges_d = sum((adj[u] & doms).bit_count() for u in range(n) if (doms >> u) & 1) // 2
    i_val = indep_dom_number(n, adj)
    rhs_422d = alpha_comp + (edges_d + 1) // 3
    rhs_repair = alpha_comp + edges_d
    return {
        "doms": doms,
        "domd": domd,
        "card_D": doms.bit_count(),
        "alpha_VD": alpha_comp,
        "edges_D": edges_d,
        "i": i_val,
        "rhs_422d": rhs_422d,
        "rhs_repair": rhs_repair,
    }


def twin_bridge_graph(k):
    n = 4 * k
    edges = []
    for i in range(k):
        for j in range(i + 1, k):
            edges.append((i, j))
            edges.append((k + i, k + j))
    for j in range(k):
        x, y, a, b = j, k + j, 2 * k + j, 3 * k + j
        edges.extend([(a, b), (x, a), (x, b), (y, a), (y, b)])
    return n, adj_from_edges(n, edges)


def check_exhaustive_small():
    summary = {}
    for n in (4, 5, 6):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        total_conn = 0
        viol_422d = 0
        eq_422d = 0
        viol_repair = 0
        for gmask in range(1 << len(pairs)):
            edges = [pairs[idx] for idx in range(len(pairs)) if (gmask >> idx) & 1]
            adj = adj_from_edges(n, edges)
            if not is_connected(n, adj):
                continue
            total_conn += 1
            st = compute_invariants(n, adj)
            if st["i"] > st["rhs_422d"]:
                viol_422d += 1
            elif st["i"] == st["rhs_422d"]:
                eq_422d += 1
            if st["i"] > st["rhs_repair"]:
                viol_repair += 1
        assert viol_422d == 0
        assert viol_repair == 0
        summary[n] = (total_conn, eq_422d, viol_422d, viol_repair)
    print(f"exhaustive connected graphs n=4..6 (total, eq_422d, viol_422d, viol_repair): {summary}")


def check_twin_bridge_family():
    print("twinBridgeGraph family k=2..9 (k, n, |D|, D_eq, alpha(V-D), |E(G[D])|, i, rhs_422d, deficit):")
    expected_mask = lambda k: ((1 << (4 * k)) - 1) ^ ((1 << (2 * k)) - 1)
    for k in range(2, 10):
        n, adj = twin_bridge_graph(k)
        assert is_connected(n, adj)
        st = compute_invariants(n, adj)
        assert st["doms"] == expected_mask(k)
        assert st["domd"] == st["doms"]
        assert st["alpha_VD"] == 2
        assert st["edges_D"] == k
        assert st["i"] == k
        assert st["i"] <= st["rhs_repair"]
        deficit = st["i"] - st["rhs_422d"]
        if k >= 4:
            assert deficit > 0
        else:
            assert deficit <= 0
        print(
            f"  ({k}, {n}, {st['card_D']}, {st['doms'] == st['domd']}, "
            f"{st['alpha_VD']}, {st['edges_D']}, {st['i']}, {st['rhs_422d']}, {deficit})"
        )


if __name__ == "__main__":
    check_exhaustive_small()
    check_twin_bridge_family()
    sys.exit(0)
