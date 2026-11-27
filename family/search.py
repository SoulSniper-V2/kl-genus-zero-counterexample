"""Enumerate one three-position extension with a three-block upper endpoint."""
from itertools import combinations, permutations
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_structure import check

DIGITS = '0123456789abcdefghijklmnopqrstuvwxyz'
def encode(p):
    return ''.join(DIGITS[i] for i in p)
def decode(word):
    return tuple(DIGITS.index(c) for c in word)
def inv(p):
    return sum(a > b for i,a in enumerate(p) for b in p[i+1:])
def cycles(x,w):
    rel = [x.index(v) for v in w]
    seen = set()
    lengths = []
    for i in range(len(rel)):
        if i in seen:
            continue
        length = 0
        while i not in seen:
            seen.add(i)
            i = rel[i]
            length += 1
        lengths.append(length)
    return sorted(lengths)
def normalize(p):
    order = {v:i for i,v in enumerate(sorted(p))}
    return tuple(order[v] for v in p)

def search(old_x, old_w, w):
    n = len(w)
    t = (n-7)//3
    target = inv(w)-(7+4*t)
    prefix = [sorted(w[:i]) for i in range(1,n)]
    for positions in combinations(range(n),3):
        if normalize([v for i,v in enumerate(w) if i not in positions]) != old_w:
            continue
        for values in combinations(range(n),3):
            available=[v for v in range(n) if v not in values]
            carried=[available[i] for i in old_x]
            for new_values in permutations(values):
                x = carried.copy()
                for i,v in zip(positions,new_values):
                    x.insert(i,v)
                if inv(x) != target or any(a == b for a,b in zip(x,w)):
                    continue
                if cycles(x,w) != [2]*(t+1)+[t+5]:
                    continue
                if not all(all(a<=b for a,b in zip(sorted(x[:i]),bounds)) for i,bounds in enumerate(prefix,1)):
                    continue
                yield encode(x), encode(w), positions, new_values

if __name__ == '__main__':
    x,w= map(decode,sys.argv[1:3])
    n=len(x)+3
    split=(n-7)//3+8
    top=tuple(range(split,n))+tuple(range(4,split))+tuple(range(4))
    for row in search(x,w,top):
        print(*row)
