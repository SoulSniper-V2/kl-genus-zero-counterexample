"""Check the coatom classification by the Bruhat prefix criterion."""
from itertools import combinations

from family import endpoints
from recurrence_probe import bruhat


def coatoms(x, w):
    result = set()
    for i, j in combinations(range(len(w)), 2):
        if w[i] <= w[j] or any(w[j] < a < w[i] for a in w[i+1:j]):
            continue
        z = list(w)
        z[i], z[j] = z[j], z[i]
        if bruhat(x, z):
            result.add((i, j))
    return result


def formula(t):
    a = 2*t-1
    b = t+4
    return {
        *((i, a+j) for i in range(a) for j in range(b-1)
          if i+j >= t-1),
        *((a+j, a+b+k) for j in range(b) for k in range(4)
          if k >= (2 if j < t else 1 if j == t else 0)),
    }


if __name__ == '__main__':
    for t in range(1, 21):
        count = len(formula(t))
        assert coatoms(*endpoints(t)) == formula(t)
        assert count == (3*t*t+15*t+24)//2
        q_coefficient = count + (t+1) - (7+4*t)
        assert q_coefficient == (3*t*t+9*t+12)//2
        print(f'{t=} {count=} {q_coefficient=}')
    assert len(coatoms(*endpoints(0))) == 10
