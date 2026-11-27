"""Find simultaneous descent steps certified to preserve mu."""
from itertools import combinations
from family import endpoints
from recurrence_probe import ALPHABET, bruhat, inverse, swap


def lower_coatoms_with_descent(v, s):
    for i, j in combinations(range(len(v)), 2):
        if s not in (i,j) and s+1 not in (i,j):
            continue
        if v[i] <= v[j] or any(v[j] < k < v[i] for k in v[i+1:j]):
            continue
        z = list(v)
        z[i], z[j] = z[j], z[i]
        if z[s] > z[s+1]:
            yield z


def reduce(x, w):
    moves = []
    while True:
        next_pair = None
        for side in ('right', 'left'):
            a, b = (x, w) if side == 'right' else (inverse(x), inverse(w))
            for s in range(len(a)-1):
                if not (a[s] > a[s+1] and b[s] > b[s+1]):
                    continue
                v = swap(b, s)
                if not bruhat(a, v):
                    kind = 'empty'
                else:
                    ascents = [i for i in range(len(a)-1)
                               if a[i] < a[i+1] and v[i] > v[i+1]]
                    if not any(j-i > 1 for i,j in combinations(ascents,2)):
                        continue
                    if any(bruhat(a, z) for z in lower_coatoms_with_descent(v, s)):
                        continue
                    kind = 'zero top-degree contributions'
                aa, bb = swap(a,s), v
                next_pair = (aa,bb) if side == 'right' else (inverse(aa),inverse(bb))
                moves.append((side,s,kind))
                break
            if next_pair:
                break
        if not next_pair:
            return x, w, moves
        x,w = next_pair


if __name__ == '__main__':
    for t in range(1, 7):
        x,w,moves=reduce(*endpoints(t))
        print(t, *(''.join(ALPHABET[v] for v in p) for p in (x,w)), moves)
