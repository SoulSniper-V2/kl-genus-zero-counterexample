"""Enumerate increasing paths in lexicographic position-transposition order."""
from collections import Counter
from itertools import combinations
from math import comb
import sys

from family import endpoints
from r_probe import r_poly


def increasing_paths(u, w, i=0, path=()):
    if i == len(u):
        yield path
        return
    if u[i] > w[i]:
        return
    if u[i] == w[i]:
        yield from increasing_paths(u, w, i+1, path)
        return
    target = u.index(w[i])
    if target <= i:
        return
    eligible = [j for j in range(i+1, target) if u[i] < u[j] < w[i]]
    for size in range(len(eligible)+1):
        for selected in combinations(eligible, size):
            if any(u[a] >= u[b] for a, b in zip(selected, selected[1:])):
                continue
            z = list(u)
            edges = tuple((i, j) for j in (*selected, target))
            for a, b in edges:
                z[a], z[b] = z[b], z[a]
            yield from increasing_paths(z, w, i+1, path+edges)


def verify(t):
    x, w = endpoints(t)
    paths = Counter(map(len, increasing_paths(x, w)))
    expected = {2*t+5+2*k: comb(t+1, k) for k in range(t+2)}
    recurrence = {k: v for k, v in enumerate(r_poly(x, w)) if v}
    assert paths == expected == recurrence
    print(t, dict(sorted(paths.items())), flush=True)
    r_poly.cache_clear()


if __name__ == '__main__':
    for t in map(int, sys.argv[1:]):
        verify(t)
    tail = ((1,0,2,6,5,4,3,7), (4,5,6,7,0,1,2,3))
    for path in increasing_paths(*tail):
        print('tail', len(path), path)
