"""Measure the two positive KL recurrence contributions and their correction."""
from pathlib import Path
import subprocess
from family import endpoints

import os
ENGINE = os.environ.get('KLC_CPP', 'klc_cpp')  # path to a klc-cpp binary (separate engine, not included)
ALPHABET = '0123456789abcdefghijklmnopqrstuvwxyz'


def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


def swap(p, i):
    return (*p[:i], p[i+1], p[i], *p[i+2:])


def bruhat(lower, upper):
    return all(a <= b for i in range(1, len(lower))
               for a, b in zip(sorted(lower[:i]), sorted(upper[:i])))


def poly(x, w):
    pair = [''.join(ALPHABET[v] for v in p) for p in (x, w)]
    result = subprocess.check_output([ENGINE, '--file', '/dev/stdin'],
                                     input=' '.join(pair)+'\n', text=True)
    return list(map(int, result.split()[-1].split(',')))


def coefficient(p, degree):
    return p[degree] if degree < len(p) else 0


def strip_empty_descents(x, w):
    moves = []
    while True:
        found = False
        for side in ('right', 'left'):
            a, b = (x, w) if side == 'right' else (inverse(x), inverse(w))
            for s in range(len(a)-1):
                if b[s] > b[s+1] and not bruhat(a, swap(b, s)):
                    assert a[s] > a[s+1]
                    a, b = swap(a, s), swap(b, s)
                    x, w = (a, b) if side == 'right' else (inverse(a), inverse(b))
                    moves.append((side, s))
                    found = True
                    break
            if found:
                break
        if not found:
            return x, w, moves


if __name__ == '__main__':
    for t in range(1, 4):
        x, w, moves = strip_empty_descents(*endpoints(t))
        print(f'{t=} {moves=}')
        mu = coefficient(poly(x, w), 3+2*t)
        for side in ('right', 'left'):
            a, b = (x, w) if side == 'right' else (inverse(x), inverse(w))
            for s in range(len(a)-1):
                if b[s] < b[s+1]:
                    continue
                assert a[s] > a[s+1]
                v = swap(b, s)
                even = coefficient(poly(a, v), 2+2*t)
                odd = coefficient(poly(swap(a, s), v), 3+2*t)
                print(side, s, 'even=',even, 'odd=',odd, 'correction=',even+odd-mu)
