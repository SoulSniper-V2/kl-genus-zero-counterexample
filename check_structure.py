#!/usr/bin/env python3
"""Check every hypothesis of PatternMiner Conjecture conj:kl-genus-zero
(arXiv:2611.33966v1, appendix) for the witnesses below. Standard library only.

Permutations are in zero-based one-line notation, one hex digit per entry
(a=10, b=11, c=12). Hypotheses checked, as defined in the paper's appendix:
  * x <= w in Bruhat order (tableau criterion)
  * d = l(w) - l(x) is odd
  * uncompressible: no i with x(i) = w(i) = j and D_{x,w}(i, j) = 0
  * the transposition graph of a saturated chain x -> w is connected
  * G = (d - m - c + 2)/2 = 0, where m = n and c = #cycles of x^{-1} w (fixed points count)
The conjecture then predicts [q^((d-1)/2)] P_{x,w} <= 1. The KL polynomial itself
is computed separately by klrec.cpp (see run_all.sh).
"""
import itertools, sys

WITNESSES = [
    ("0543219876", "5789023461"),        # S10, mu = 4 (smallest possible rank)
    ("10765432ba98", "479ab0135682"),    # S12, (m,d,c) = (12,13,3), mu = 4
    ("54b2a10c87639", "abc4567890123"),  # S13, d = 15, c = 4, mu = 7
]

def check(xs, ws):
    x = [int(ch, 16) for ch in xs]; w = [int(ch, 16) for ch in ws]; n = len(x)
    assert sorted(x) == list(range(n)) and sorted(w) == list(range(n))
    length = lambda p: sum(p[i] > p[j] for i in range(n) for j in range(i + 1, n))
    def leq(u, v):
        return all(a <= b for k in range(1, n) for a, b in zip(sorted(u[:k]), sorted(v[:k])))
    d = length(w) - length(x)
    xinv = [0] * n
    for i, v in enumerate(x): xinv[v] = i
    rel = [xinv[w[i]] for i in range(n)]          # x^{-1} w
    seen, c = [False] * n, 0
    for i in range(n):
        if not seen[i]:
            c += 1; j = i
            while not seen[j]: seen[j] = True; j = rel[j]
    D = lambda i, j: sum(w[k] >= j for k in range(i)) - sum(x[k] >= j for k in range(i))
    compressible = [i for i in range(n) if x[i] == w[i] and D(i, x[i]) == 0]
    # saturated chain: repeatedly apply a Bruhat cover that stays below w
    u, edges = x[:], []
    while u != w:
        for i, j in itertools.combinations(range(n), 2):
            if u[i] < u[j] and not any(u[i] < u[k] < u[j] for k in range(i + 1, j)):
                v = u[:]; v[i], v[j] = v[j], v[i]
                if leq(v, w): u = v; edges.append((i, j)); break
        else:
            raise RuntimeError("no cover found")
    parent = list(range(n))
    def find(a):
        while parent[a] != a: a = parent[a]
        return a
    for i, j in edges: parent[find(i)] = find(j)
    components = len({find(i) for i in range(n)})
    G2 = d - n - c + 2
    ok = leq(x, w) and d % 2 == 1 and not compressible and components == 1 and G2 == 0 and len(edges) == d
    print(f"x={xs} w={ws}: n={n} l(x)={length(x)} l(w)={length(w)} d={d} c={c} "
          f"uncompressible={not compressible} connected={components == 1} G={G2 // 2} "
          f"-> conjecture predicts [q^{(d - 1) // 2}]P <= 1   {'HYPOTHESES OK' if ok else 'FAIL'}")
    return ok

if __name__ == "__main__":
    sys.exit(0 if all([check(*p) for p in WITNESSES]) else 1)
