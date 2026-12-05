"""Finite unbiased and biased two-prior physical games, with exact rational risks."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache


def physical_risks(n, r):
    # Unnormalized transcript mass is recomputed directly, allowing any joint guess.
    counts = tuple((s, u, r ** u.bit_count() * (1-r) ** (n-u.bit_count()) / 2)
                   for s in range(2) for u in range(2**n))
    masks = tuple(sum(1 << j for j, (s, u, _) in enumerate(counts)
                      if s == color and ((u >> i) & 1))
                  for i in range(n) for color in range(2))

    @lru_cache(None)
    def risk(live, b):
        groups = defaultdict(Fraction)
        for j, (_, u, p) in enumerate(counts):
            if (live >> j) & 1:
                groups[u] += p
        best = sum(groups.values())-max(groups.values())
        if b and best:
            for mask in masks:
                yes = live & mask
                no = live ^ yes
                if yes and no:
                    best = min(best, risk(yes, b-1) + risk(no, b-1))
        return best

    root = (1 << len(counts))-1
    return tuple(risk(root, n+m) for m in range(n))


cases = 0
for n in range(1, 5):
    for r in map(Fraction, ('1/5', '1/2', '3/4')):
        for m, error in enumerate(physical_risks(n, r)):
            lower = min(r,1-r) * (1-r)**m / 2
            upper = (1-r)**m * (1-(1-r)**(n-m)) / 2
            assert lower <= error <= upper, (n, r, m, lower, error, upper)
            cases += 1
print(f'Verified {cases} two-source physical Bayes risks through four copies.')
