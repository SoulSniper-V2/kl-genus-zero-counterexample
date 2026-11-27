"""Verify the displayed chain, cycles, and simultaneous embeddings."""
from family import endpoints, relative_cycles


def displayed_chain(t):
    if t == 0:
        return [(0, 3), (1, 3), (2, 3), (2, 5), (3, 4), (4, 5), (4, 6)]
    h, r, m = 2*t-2, 3*t-2, 3*t+1
    return [
        *((i, r-i) for i in range(t-1)),
        *((i, i+1) for i in range(t-1, 2*t-2)),
        *((h, j) for j in range(2*t, r+1)),
        (h, m),
        *((i, i+1) for i in range(2*t-1, r)),
        (r, m),
        (m-2, m), (m-2, m+3), (m-1, m), (m-1, m+2), (m, m+1),
        *((m+1, j) for j in range(m+2, m+6)),
    ]


def displayed_cycles(t):
    if t == 0:
        return [[0, 3, 4, 6, 1], [2, 5]]
    h, r, m = 2*t-2, 3*t-2, 3*t+1
    return [
        *([i, r-i] for i in range(t-1)),
        [m-2, m+3],
        [m-1, m+2],
        [*range(t-1, h+1), m, m+1, m+5, m+4, 2*t-1],
    ]


def normalize(values):
    ranks = {v: i for i, v in enumerate(sorted(values))}
    return tuple(ranks[v] for v in values)


def verify(t):
    x, w = endpoints(t)
    u = list(x)
    chain = displayed_chain(t)
    assert len(chain) == 7+4*t
    components = list(range(len(x)))
    for i, j in chain:
        a, b = u[i], u[j]
        assert i < j and a < b and not any(a < v < b for v in u[i+1:j])
        u[i], u[j] = b, a
        old, new = components[i], components[j]
        components = [new if k == old else k for k in components]
    assert tuple(u) == w and len(set(components)) == 1
    assert sorted(displayed_cycles(t)) == relative_cycles(x, w)

    if t:
        drops = {0, t, 2*t} if t >= 2 else {3, 7, 8}
        truncated = tuple(normalize([v for i, v in enumerate(p) if i not in drops])
                          for p in (x, w))
        assert truncated == endpoints(t-1)


if __name__ == '__main__':
    for t in range(101):
        verify(t)
    print('Displayed chains, cycles and simultaneous embeddings verified for t=0..100.')
