"""Exact finite checks for the tagged missing probe and four-symbol obstruction."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product


def tagged_optimum(n, weights):
    full = tuple(product(range(4), repeat=n))
    answers = [tuple(x % 2 if x < 2 else 2 for x in word) for word in full]
    mass = [weights(sum(x >= 2 for x in word)) for word in full]

    @lru_cache(None)
    def value(indices, available, budget):
        scores = defaultdict(Fraction)
        for i in indices:
            scores[answers[i]] += mass[i]
        total = sum(scores.values())
        best = total - max(scores.values(), default=0)
        if budget and best:
            for j in available:
                axis, bit = divmod(j, 2)
                yes = tuple(i for i in indices if full[i][axis] >> bit & 1)
                no = tuple(i for i in indices if not full[i][axis] >> bit & 1)
                if not yes or not no:
                    continue
                rest = tuple(k for k in available if k != j)
                risk = value(yes, rest, budget - 1) + value(no, rest, budget - 1)
                best = min(risk, best)
        return best

    assert sum(mass) == 1
    return value(tuple(range(len(full))), tuple(range(2*n)), 2*n-1)


def cert_profiles():
    labels = (0, 0, 1, 2)
    full = tuple(range(4))

    @lru_cache(None)
    def solve(left, right, cap):
        pairs = tuple(product(left, right))
        known = len({(labels[x], labels[y]) for x, y in pairs}) == 1
        counts = tuple(sum((x >= 2)+(y >= 2) == k for x, y in pairs)
                       for k in range(3))
        rows = {(0, 0, 0) if known else counts}
        if cap and not known:
            for axis, symbols in enumerate((left, right)):
                for picked in symbols:
                    other = tuple(x for x in symbols if x != picked)
                    if not other:
                        continue
                    yes = ((picked,), right) if axis == 0 else (left, (picked,))
                    no = (other, right) if axis == 0 else (left, other)
                    for a in solve(*yes, cap-1):
                        for b in solve(*no, cap-1):
                            rows.add(tuple(x+y for x, y in zip(a, b)))
        return tuple(sorted(a for a in rows if not any(
            b != a and all(x <= y for x, y in zip(b, a)) for b in rows)))

    return solve(full, full, 3)


for n in range(1, 4):
    correlated = lambda k: Fraction(2 if k == 0 else int(k == 1), (n+2)*2**n)
    assert tagged_optimum(n, correlated) == Fraction(1, n+2)
    for s in map(Fraction, ('0', '1/8', '1/3', '1/2', '4/5', '1')):
        iid = lambda k: s**k * (1-s)**(n-k) / 2**n
        assert tagged_optimum(n, iid) == min((1-s)**n/2, s*(1-s)**(n-1))
rows = cert_profiles()
assert rows == ((1,6,4), (2,5,2), (2,6,1), (4,3,2), (4,4,1))
assert min(Fraction(x+y,12) for x,y,z in rows) == Fraction(7,12)
assert min(Fraction(x+y+z,16) for x,y,z in rows) == Fraction(9,16)
print('Exact dynamic programs passed 21 tagged physical risks and all five two-copy certification profiles.')
