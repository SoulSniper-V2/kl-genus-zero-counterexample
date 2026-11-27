#!/usr/bin/env python3
"""Generate the block family and verify its Bruhat interval data."""
import argparse
from itertools import combinations
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_structure import check as published_check


def endpoints(t):
    if t == 0:
        return tuple(map(int, '2106435')), tuple(map(int, '6234501'))
    n = 7 + 3*t
    x = (
        *range(t+3, 3, -1),
        *range(2*t+7, n-1),
        2,
        *range(2*t+6, t+7, -1),
        1, 0, n-1, t+6, t+5, t+4, 3, t+7,
    )
    w = (*range(t+8, n), *range(4, t+8), 0, 1, 2, 3)
    return x, w


def inversion_count(p):
    return sum(a > b for a, b in combinations(p, 2))


def relative_cycles(x, w):
    inverse = {v: i for i, v in enumerate(x)}
    relative = [inverse[v] for v in w]
    unseen = set(range(len(x)))
    cycles = []
    while unseen:
        i = min(unseen)
        cycle = []
        while i in unseen:
            unseen.remove(i)
            cycle.append(i)
            i = relative[i]
        cycles.append(cycle)
    return cycles


def verify(t, x, w):
    n = 7 + 3*t
    assert sorted(x) == sorted(w) == list(range(n))
    assert all(a != b for a, b in zip(x, w))
    cycles = relative_cycles(x, w)
    assert sorted(map(len, cycles)) == [2]*(t+1) + [t+5]
    d = inversion_count(w) - inversion_count(x)
    assert d == 7 + 4*t and d % 2 == 1

    # Generic saturated-chain search with the sorted-prefix Bruhat criterion.
    bounds = [sorted(w[:i]) for i in range(1, n)]
    def below_top(u):
        return all(a <= b for i, bound in enumerate(bounds, 1)
                   for a, b in zip(sorted(u[:i]), bound))

    u = list(x)
    assert below_top(u)
    chain = []
    while tuple(u) != w:
        for i, j in combinations(range(n), 2):
            a, b = u[i], u[j]
            if a >= b or any(a < v < b for v in u[i+1:j]):
                continue
            u[i], u[j] = b, a
            if below_top(u):
                chain.append((i, j))
                break
            u[i], u[j] = a, b
        else:
            raise AssertionError("No cover below w")
    assert len(chain) == d
    reached = {0}
    for _ in range(n):
        for i, j in chain:
            if i in reached or j in reached:
                reached.update((i, j))
    assert len(reached) == n
    assert d - n - len(cycles) + 2 == 0
    return chain, cycles


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('t', type=int, nargs='+')
    parser.add_argument('--pairs', action='store_true', help='emit raw pairs for a KL engine')
    parser.add_argument('--detail', action='store_true', help='print chain and relative cycles')
    args = parser.parse_args()
    for t in args.t:
        if t < 0:
            parser.error('t must be nonnegative')
        x, w = endpoints(t)
        alphabet = '0123456789abcdefghijklmnopqrstuvwxyz'
        xword, wword = (
            ''.join(alphabet[v] for v in p) if len(p) <= len(alphabet)
            else ','.join(map(str, p)) for p in (x, w)
        )
        if args.pairs:
            print(xword, wword)
            continue
        chain, cycles = verify(t, x, w)
        print(f"t={t} x={xword} w={wword} n={len(x)} d={len(chain)} c={len(cycles)} G=0 OK")
        if len(x) <= 16:
            assert published_check(xword, wword)
        if args.detail:
            print('chain', chain)
            print('cycles', cycles)


if __name__ == '__main__':
    main()
