"""Independent, unpruned exact enumeration for the five-fair-bit query review."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import prod


@cache
def histograms(outputs):
    if len(set(outputs)) == 1:
        return {(len(outputs),) + (0,) * ((len(outputs) - 1).bit_length())}
    result = set()
    for bit in range((len(outputs) - 1).bit_length()):
        left = tuple(v for i, v in enumerate(outputs) if not ((i >> bit) & 1))
        right = tuple(v for i, v in enumerate(outputs) if (i >> bit) & 1)
        for a, b in product(histograms(left), histograms(right)):
            result.add((0,) + tuple(u + v for u, v in zip(a, b)))
    return result


truth = tuple(int(i >= 16) * ((987 >> (i % 16)) & 1) for i in range(32))
totals = histograms(truth)
cdfs = {tuple(sum(profile[:i+1]) for i in range(6)) for profile in totals}
efficient = {a for a in cdfs if not any(a != b and all(x <= y for x, y in zip(a, b)) for b in cdfs)}
assert efficient == {(0, 16, 16, 16, 32, 32), (0, 16, 16, 24, 28, 32)}
tag_first = {(0,) + tuple(x+y for x, y in zip(a, b)) for a, b in
             product(histograms(truth[:16]), histograms(truth[16:]))}
assert {(0, 16, 0, 0, 16, 0), (0, 16, 0, 8, 4, 4)} <= tag_first
for masses, sizes, depths in [([1, 29], [16, 16], [1, 4]),
                               ([3, 7, 7, 13], [16, 8, 4, 4], [1, 3, 4, 5])]:
    assert sum(Q(a, 30) * d for a, d in zip(masses, depths)) == Q(39, 10) > Q(35, 9)
    assert prod(Q(32 * a, 30 * b)**a for a, b in zip(masses, sizes)) < Q(100, 57)**30
assert (1+8*(Q(1,2)*Q(3,2)**2 + Q(1,4)*Q(3,2)**3 + Q(1,4)*Q(3,2)**4))/2 == Q(215,16)
assert 215**9 < 3**26 * 9**9
print(f"{len(totals)} unpruned attainable profiles; exactly two maximal CDFs; both tag-first; KL and moment pass")
