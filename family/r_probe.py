"""Compute exact Dyer-normalized R-polynomials by the simple-reflection recurrence."""
from functools import cache
from family import endpoints
from recurrence_probe import bruhat, inverse, swap


@cache
def r_poly(x, w):
    if x == w:
        return (1,)
    if not bruhat(x, w):
        return ()
    for a,b in ((x,w), (inverse(x),inverse(w))):
        for s in range(len(w)-1):
            if b[s] > b[s+1] and a[s] > a[s+1]:
                return r_poly(swap(a,s),swap(b,s))
    s = next(i for i in range(len(w)-1) if w[i] > w[i+1])
    v, xs = swap(w,s), swap(x,s)
    first, second = r_poly(xs,v), r_poly(x,v)
    ans = [0]*max(len(first),len(second)+1)
    for i,c in enumerate(first):
        ans[i] += c
    for i,c in enumerate(second,1):
        ans[i] += c
    return tuple(ans)


if __name__ == '__main__':
    import sys
    for t in map(int, sys.argv[1:]):
        r_poly.cache_clear()
        terms = r_poly(*endpoints(t))
        print(t, [(i,v) for i,v in enumerate(terms) if v], r_poly.cache_info(), flush=True)
