"""Screen the published exponential web family and its promotion orbit for genus zero."""
import sys
from family import inversion_count, relative_cycles
from recurrence_probe import bruhat


def tableau(word):
    return [[i for i, letter in enumerate(word) if letter == row] for row in 'ABC']


def permutation(rows):
    return tuple(value for row in reversed(rows) for value in row)


def promotion(rows):
    rows = [row.copy() for row in rows]
    width = len(rows[0])
    i = j = 0
    while (i,j) != (2,width-1):
        if j+1 < width and (i == 2 or rows[i][j+1] < rows[i+1][j]):
            rows[i][j] = rows[i][j+1]
            j += 1
        else:
            rows[i][j] = rows[i+1][j]
            i += 1
    rows[i][j] = 3*width
    return [[value-1 for value in row] for row in rows]


def compress(x, w):
    drop = set()
    for i, a in enumerate(x):
        if a == w[i] and sum(v < a for v in x[:i]) == sum(v < a for v in w[:i]):
            drop.add(i)
    removed = sorted(x[i] for i in drop)
    return tuple(tuple(v-sum(r<v for r in removed) for i,v in enumerate(p) if i not in drop)
                 for p in (x,w))


def verify_published_cycles(x, w, m):
    long_cycle = [
        2, 5,
        *(v for i in range(m) for v in (9*i+11, 9*i+14)),
        9*m+8, 9*m+10, 9*m+9,
        *(v for i in reversed(range(m)) for v in (9*i+12, 9*i+9)),
        4, 6, 3,
    ]
    cycles = [
        long_cycle,
        *([9*i+8, 9*i+13, 9*i+15, 9*i+10] for i in range(m)),
        *([9*i+16] for i in range(m)),
        [0], [1], [7], [9*m+11],
    ]
    computed = {x[j]: w[j] for j in range(len(x))}
    proposed = {v: cycle[(i+1) % len(cycle)] for cycle in cycles
                for i, v in enumerate(cycle)}
    assert computed == proposed
    assert inversion_count(w) - inversion_count(x) == 17*m+11


def screen(m):
    assert m % 2 == 0
    n = 12+9*m
    a = tableau('ABC'*(n//3))
    b = tableau('ABAAAC'+'BBBAACACC'*m+'BBCBCC')
    verify_published_cycles(permutation(a), permutation(b), m)
    start = a,b
    minimum = None
    original = None
    for k in range(n):
        x,w = permutation(a), permutation(b)
        if inversion_count(x) > inversion_count(w):
            x,w = w,x
        x,w = compress(x,w)
        d = inversion_count(w)-inversion_count(x)
        c = len(relative_cycles(x,w))
        assert d % 2
        data = (d-len(x)-c+2, k, len(x), d, c)
        if original is None:
            original = data
        if minimum is None or data < minimum:
            assert bruhat(x,w)
            minimum = data
        a,b = promotion(a),promotion(b)
        if (a,b) == start:
            break
    return k+1, original, minimum


if __name__ == '__main__':
    for m in map(int,sys.argv[1:]):
        print(m,screen(m),flush=True)
