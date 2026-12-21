"""Independent audit of a claimed total domination polynomial.

Usage: python3 audit_independent.py GRAPH.edgelist POLYNOMIAL.txt.gz CERTIFICATE.json

The audit reads only the edge list, the claimed coefficient file, and the
valley degrees in the certificate. It imports no other code from this
repository and makes no assumption about layers, cells, or offsets.

Method
------
1. Parse and validate the graph (simple, connected, degrees, bipartiteness).
2. Total domination as a monotone CNF: one clause N(v) per vertex v.
   Every support vertex of a leaf is forced into the set.  Clauses that contain
   a forced vertex are satisfied.  The forced vertex's own clause is handled by
   inclusion-exclusion.
3. Variables in no remaining clause are free and contribute (1+x) each.
4. "Clause twins" (variables whose clauses are all binary with the same set of
   partners and that share no clause) are merged into one variable with weights
   w0 = (1+x)^k - x^k, w1 = x^k. This rule is exact (see the docstring of
   compress_twins).
5. Generic min-degree variable elimination over the remaining CNF. It works
   with scalars mod p at a random point x.
6. Compare with the claimed polynomial evaluated mod p at the same x (Horner).
   If they agree at random points for several primes, the claim is correct with
   overwhelming probability (Schwartz-Zippel).
7. Recompute turning points and the strict valley from the exact integers in
   the coefficient file.

The script also cross-checks the CNF engine against brute force on small
random graphs (with forced leaves and twins) to validate the reduction.
"""

import gzip
import json
import random
import sys
from collections import defaultdict, deque
from fractions import Fraction
from itertools import product

import numpy as np


def read_graph(path):
    edges = [tuple(map(int, s.split())) for s in open(path) if s.strip()]
    n = 1 + max(max(e) for e in edges)
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert u != v, "loop"
        assert v not in adj[u], "multi-edge"
        adj[u].add(v)
        adj[v].add(u)
    return n, edges, adj


def graph_stats(n, edges, adj):
    colour = {0: 0}
    q = deque([0])
    bip = True
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v not in colour:
                colour[v] = 1 - colour[u]
                q.append(v)
            elif colour[v] == colour[u]:
                bip = False
    deg = [len(a) for a in adj]
    return dict(n=n, m=len(edges), connected=len(colour) == n, bipartite=bip,
                isolated=sum(d == 0 for d in deg), min_deg=min(deg), max_deg=max(deg))


# ---------------------------------------------------------------- CNF engine

def build_cnf(n, adj):
    """Return (forced, clauses, hub_clause_terms) for total domination."""
    forced = {next(iter(adj[v])) for v in range(n) if len(adj[v]) == 1}
    clauses = []
    for v in range(n):
        c = frozenset(adj[v])
        if c & forced:
            continue
        assert c, "isolated vertex -> no total dominating set"
        clauses.append(c)
    # Clauses of forced vertices whose neighbourhoods contain a forced vertex
    # are already removed above, so no inclusion-exclusion is needed for them.
    return forced, clauses


def count_mod(n, forced, clauses, x, p):
    """Weighted count sum_{D} x^{|D|} mod p with forced vertices in D."""
    if any(not c for c in clauses):
        return 0
    used = set().union(*clauses) if clauses else set()
    assert not (used & forced)
    free = n - len(forced) - len(used)
    weights = {v: (1, x % p) for v in used}
    clauses, weights = compress_twins(clauses, weights, x, p)
    val = eliminate(clauses, weights, p)
    return val * pow(x, len(forced), p) % p * pow(1 + x, free, p) % p


def compress_twins(clauses, weights, x, p):
    """Merge variables whose clauses are all binary with identical partner sets.

    Let K be such a class (size k), pairwise not in a common clause, with
    partner set P.  The constraint is AND_{b in P} (b OR k_i) for all i.  If all
    b in P are 1 the class is free: (1+x)^k.  Otherwise every k_i is 1: x^k.
    One variable s with w1 = x^k, w0 = (1+x)^k - x^k and clauses (s OR b)
    gives exactly the same sums.  (Partners are always outside K because no two
    members share a clause.)
    """
    occ = defaultdict(list)
    for c in clauses:
        for v in c:
            occ[v].append(c)
    key = {}
    for v, cs in occ.items():
        if all(len(c) == 2 for c in cs):
            key[v] = frozenset(next(iter(c - {v})) for c in cs)
    classes = defaultdict(list)
    for v, k in key.items():
        classes[k].append(v)
    rename = {}
    new_weights = dict(weights)
    for partners, members in classes.items():
        if len(members) < 2 or partners & set(members):
            continue
        k = len(members)
        rep = members[0]
        for v in members:
            rename[v] = rep
            if v != rep:
                del new_weights[v]
        w1 = pow(x, k, p)
        new_weights[rep] = ((pow(1 + x, k, p) - w1) % p, w1)
    new_clauses = {frozenset(rename.get(v, v) for v in c) for c in clauses}
    return list(new_clauses), new_weights


def eliminate(clauses, weights, p):
    """Generic min-degree variable elimination on the 0/1 clause factors."""
    factors = []  # (vars tuple, ndarray int64)
    for c in clauses:
        vs = tuple(sorted(c))
        t = np.ones((2,) * len(vs), dtype=np.int64)
        t[(0,) * len(vs)] = 0
        factors.append((vs, t))
    for v, (w0, w1) in weights.items():
        factors.append(((v,), np.array([w0 % p, w1 % p], dtype=np.int64)))

    def multiply(f, g):
        fv, ft = f
        gv, gt = g
        allv = tuple(sorted(set(fv) | set(gv)))
        def expand(vs, t):
            idx = [allv.index(v) for v in vs]
            order = np.argsort(idx)
            t = np.transpose(t, order)
            shape = [1] * len(allv)
            for i in sorted(idx):
                shape[i] = 2
            return t.reshape(shape)
        return allv, (expand(fv, ft) * expand(gv, gt)) % p

    live = set(weights)
    max_scope = 0
    while live:
        nbr = defaultdict(set)
        for vs, _ in factors:
            for v in vs:
                nbr[v].update(vs)
        v = min(live, key=lambda u: (len(nbr[u]), u))
        mine = [f for f in factors if v in f[0]]
        factors = [f for f in factors if v not in f[0]]
        prod_f = mine[0]
        for f in mine[1:]:
            prod_f = multiply(prod_f, f)
        vs, t = prod_f
        max_scope = max(max_scope, len(vs))
        axis = vs.index(v)
        t = t.sum(axis=axis) % p
        factors.append((vs[:axis] + vs[axis + 1:], t))
        live.discard(v)
    result = 1
    for vs, t in factors:
        assert vs == ()
        result = result * int(t) % p
    eliminate.max_scope = max_scope
    return result


def total_dom_mod(n, adj, x, p):
    """D_t(G, x) mod p.

    Forced vertices (supports of leaves) are in every total dominating set.
    Clauses containing a forced vertex are satisfied and dropped.  The clauses
    N(f) of forced vertices f that contain no forced vertex can be very large
    (N(hub) here has 301 literals).  They are removed and handled by
    inclusion-exclusion over subsets S of them:
        sum_S (-1)^|S| F(remaining clauses, all vars of U_{f in S} N(f) := 0).
    """
    forced, clauses = build_cnf(n, adj)
    big = [frozenset(adj[f]) for f in forced if frozenset(adj[f]) in set(clauses)]
    rest = [c for c in clauses if c not in set(big)]
    total = 0
    for pick in product((0, 1), repeat=len(big)):
        zero = set().union(*[c for c, b in zip(big, pick) if b]) if any(pick) else set()
        sub = [c - zero for c in rest]
        # zeroed variables contribute weight 1; treat them as removed vertices
        val = count_mod(n - len(zero), forced, sub, x, p) if all(sub) else 0
        total += (-1) ** sum(pick) * val
    return total % p, forced, rest


def horner_mod(coeffs, x, p):
    r = 0
    for c in reversed(coeffs):
        r = (r * x + c) % p
    return r


def brute_total_dom(n, adj):
    masks = [sum(1 << u for u in a) for a in adj]
    cnt = [0] * (n + 1)
    for s in range(1 << n):
        if all(m & s for m in masks):
            cnt[bin(s).count("1")] += 1
    return cnt


def self_test(trials=300, p=2147483629):
    rng = random.Random(1)
    for _ in range(trials):
        n = rng.randint(3, 13)
        adj = [set() for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < rng.choice([0.15, 0.3, 0.5]):
                    adj[u].add(v); adj[v].add(u)
        # sometimes add twin-heavy structure: hub + leaf + bridges
        if rng.random() < 0.5 and n >= 6:
            hub = 0
            leaf = n
            adj.append(set())
            adj[hub].add(leaf); adj[leaf].add(hub)
            n += 1
            for u in range(1, n - 1):
                if rng.random() < 0.6:
                    adj[hub].add(u); adj[u].add(hub)
        if any(not a for a in adj):
            continue
        cnt = brute_total_dom(n, adj)
        for _ in range(2):
            x = rng.randrange(p)
            got, _, _ = total_dom_mod(n, adj, x, p)
            assert got == horner_mod(cnt, x, p), (n, adj)
    print("self-test passed on", trials, "random graphs")


def turning_points(c):
    signs = []
    for i in range(len(c) - 1):
        if c[i + 1] != c[i]:
            signs.append((i, 1 if c[i + 1] > c[i] else -1))
    turns = []
    for (i, s), (j, t) in zip(signs, signs[1:]):
        if s != t:
            turns.append(("peak" if s > 0 else "valley", i + 1, j))
    return turns


def main(graph_path, poly_path, certificate_path):
    n, edges, adj = read_graph(graph_path)
    print("graph:", graph_stats(n, edges, adj))
    coeffs = [int(s) for s in gzip.open(poly_path, "rt").read().split()]
    assert len(coeffs) == n + 1, len(coeffs)
    with open(certificate_path) as handle:
        certificate = json.load(handle)
    self_test()
    rng = random.SystemRandom()
    for p in (2147483629, 2147483587, 1000000007, 998244353):
        for _ in range(3):
            x = rng.randrange(2, p - 1)
            got, forced, clauses = total_dom_mod(n, adj, x, p)
            want = horner_mod(coeffs, x, p)
            print(f"p={p} x={x}: elimination={got} claimed={want} "
                  f"{'OK' if got == want else 'MISMATCH'}  (max factor scope "
                  f"{eliminate.max_scope}, forced={sorted(forced)}, clauses={len(clauses)})")
            assert got == want
    assert coeffs[n] == 1
    turns = turning_points(coeffs)
    print("turning points (type, first, last):", turns)
    for witness in certificate["strict_valleys"]:
        i, j, k = witness["degrees"]
        a, b, c = coeffs[i], coeffs[j], coeffs[k]
        assert 0 < b < min(a, c)
        assert [str(a), str(b), str(c)] == witness["coefficients"]
        print(f"strict valley at {j} between peaks {i} and {k}:",
              f"ratios {float(Fraction(a, b)):.18f} and {float(Fraction(c, b)):.18f}")
        for d in range(i - 4, k + 5):
            print(d, f"{coeffs[d] / coeffs[j]:.15f}")
    print("audit passed")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2], sys.argv[3])
